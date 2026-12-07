module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Ashutosh Nayyar, "Optimal
   Symmetric Strategies in Multi-Agent Systems with Decentralized Information",
   arXiv:2307.07150 (v1), https://arxiv.org/abs/2307.07150. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2307_07150.Defs
import Mathlib.Topology.Algebra.Monoid

/-!
# Common-Information Coordinator Equivalence, Belief Update, and Dynamic Programming
This module formalizes under standard Lean axioms the common-information coordinator reformulation
for two-agent symmetric decentralized stochastic teams, the strategy-independent Bayesian belief
update for the coordinator's conditional distribution over system states and private observations,
continuity and attainment of the Bellman prescription minimum on the compact prescription simplex,
and the backward dynamic program constructing optimal coordination and symmetric behavioral
strategies.
## Main declarations
- `Papers.arxiv_2307_07150.coordOfSym`, `Papers.arxiv_2307_07150.reconstructPrescHistory`,
  `Papers.arxiv_2307_07150.symOfCoord`, `Papers.arxiv_2307_07150.coordRollout_coordOfSym_map`,
  `Papers.arxiv_2307_07150.coordRollout_eq_rollout_symOfCoord_map`,
  `Papers.arxiv_2307_07150.expectedCost_eq_coordExpectedCost_coordOfSym`,
  `Papers.arxiv_2307_07150.expectedCost_symOfCoord`,
  `Papers.arxiv_2307_07150.isOptimalCoord_coordOfSym_iff`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_symOfCoord_iff`: translations between symmetric
  behavioral strategies and coordinator strategies preserving rollouts, expected costs, and
  optimality.
- `Papers.arxiv_2307_07150.BeliefState`, `Papers.arxiv_2307_07150.CoordBelief`,
  `Papers.arxiv_2307_07150.coordObsPMF`, `Papers.arxiv_2307_07150.coordCommPMF`,
  `Papers.arxiv_2307_07150.initCommPMF`, `Papers.arxiv_2307_07150.initCoordBelief`,
  `Papers.arxiv_2307_07150.coordBelief`, `Papers.arxiv_2307_07150.stepStateActionPMF`,
  `Papers.arxiv_2307_07150.stepJointPMF`, `Papers.arxiv_2307_07150.stepNextPMF`,
  `Papers.arxiv_2307_07150.stepIncrPMF`, `Papers.arxiv_2307_07150.beliefUpdate`,
  `Papers.arxiv_2307_07150.coordBelief_succ_eq_beliefUpdate`: coordinator conditional belief,
  disintegration identities, one-step transition kernels, strategy-independent Bayesian update
  $\eta_t$, and almost-sure evolution of $\Pi_t$.
- `Papers.arxiv_2307_07150.stepExpectedCost`, `Papers.arxiv_2307_07150.dpValueAux`,
  `Papers.arxiv_2307_07150.dpValue`, `Papers.arxiv_2307_07150.dpQ`,
  `Papers.arxiv_2307_07150.SimplexPrescription`, `Papers.arxiv_2307_07150.simplexPrescEquiv`,
  `Papers.arxiv_2307_07150.unnormValue`, `Papers.arxiv_2307_07150.unnormBayesNumerator`,
  `Papers.arxiv_2307_07150.continuous_dpQ_simplex`,
  `Papers.arxiv_2307_07150.exists_isLeast_dpQ`,
  `Papers.arxiv_2307_07150.exists_dpQ_eq_dpValue`: dynamic-programming value and action-value
  functions, compactness of $\mathcal{B}_t$, joint continuity of `unnormValue`, and attainment of
  the Bellman minimum.
- `Papers.arxiv_2307_07150.initExpectedDPValue`,
  `Papers.arxiv_2307_07150.initExpectedDPValue_le_coordExpectedCost`,
  `Papers.arxiv_2307_07150.trackedBelief`, `Papers.arxiv_2307_07150.dpOptimalPresc`,
  `Papers.arxiv_2307_07150.dpCoordStrategy`,
  `Papers.arxiv_2307_07150.coordExpectedCost_dpCoordStrategy_eq`,
  `Papers.arxiv_2307_07150.isOptimalCoord_dpCoordStrategy`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_symOfCoord_dpCoordStrategy`: lower-bound
  verification, sufficient Bellman optimality criterion, and optimal coordinator and symmetric
  agent strategies.
## Source correspondence
Source file: `main.tex` (`arXiv:2307.07150v1`):
- Section III, Lemma 1 (`main.tex:454-465`): `coordOfSym`, `reconstructPrescHistory`, `symOfCoord`,
  `mem_support_coordRollout_prescHistory_eq`, `coordRollout_coordOfSym_map`,
  `coordRollout_eq_rollout_symOfCoord_map`, `coordStageStateActionPMF_coordOfSym`,
  `stageStateActionPMF_symOfCoord`, `expectedCost_eq_coordExpectedCost_coordOfSym`,
  `expectedCost_symOfCoord`, `coordENNRealExpectedCost`, `isOptimalCoord_coordOfSym_iff`,
  `isOptimalSymmetric_symOfCoord_iff`, `range_expectedCost_sym_eq_range_coordExpectedCost`.
- Section III, Equation (12) & Lemma 2 (`\label{lemma:belief_update}`, `\eqref{coord:prob1_belief}`,
  `main.tex:470-481`): `BeliefState`, `CoordBelief`, `coordObsPMF`, `coordCommPMF`, `initCommPMF`,
  `initCoordBelief`, `coordBelief`, `coordBelief_apply_of_ne_zero`, `coordBelief_mul_coordObsPMF`,
  `stepNextPMF`, `stepIncrPMF`, `beliefUpdate`, `beliefUpdate_mul_stepIncrPMF`,
  `coordBelief_succ_eq_beliefUpdate`, `trackedBelief`, `coordBelief_eq_trackedBelief`.
- Section III, Theorem 1 & Remarks 3–4 (`\label{thm:dp}`, `\eqref{eq:DP1_new}`, `main.tex:489-522`):
  `stepStateActionPMF`, `stepJointPMF`, `stepExpectedCost`, `dpValueAux`, `dpValue`, `dpQ`,
  `dpValue_self`, `dpValue_eq_sInf`, `SimplexPrescription`, `compactSpace_simplexPrescription`,
  `simplexPrescEquiv`, `unnormValue`, `unnormBayesNumerator`, `continuous_unnormValue`,
  `continuous_dpQ_simplex`, `exists_isLeast_dpQ`, `exists_dpQ_eq_dpValue`, `initExpectedDPValue`,
  `initExpectedDPValue_le_coordExpectedCost`, `dpOptimalPresc`, `dpCoordStrategy`,
  `coordExpectedCost_dpCoordStrategy_eq`, `isOptimalCoord_dpCoordStrategy`,
  `isOptimalSymmetric_symOfCoord_dpCoordStrategy`.
## Formalization Notes
None.
-/
@[expose] public section
open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u
private lemma pmf_map_injective_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [hf.eq_iff, ha'.symm]
private lemma pmf_map_eq_zero_of_forall_ne {α β : Type*} (p : PMF α) {f : α → β} {b : β}
    (hb : ∀ a, b ≠ f a) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hb a)

/-! ### Equivalence Between Symmetric Strategies and Coordination Strategies -/
section StrategyTranslation

variable {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u} {U : Type*} {T : ℕ}

/-- Converts a behavioral strategy `g` into the coordination strategy assigning prescription
$p \mapsto g_t(p, c_t)$ at common history $c_t$, ignoring past prescriptions. -/
def coordOfSym (g : AgentStrategy Priv InitComm Incr U T) : CoordStrategy Priv InitComm Incr U T :=
  fun t c _ p ↦ g t p c
lemma coordOfSym_def (g : AgentStrategy Priv InitComm Incr U T) :
    coordOfSym g = fun t c _ p ↦ g t p c := rfl
@[simp, grind =]
lemma coordOfSym_apply (g : AgentStrategy Priv InitComm Incr U T) (t : Fin T)
    (c : HistoryPrefix InitComm Incr t.val) (γs : PrescHistory Priv U t.val) (p : Priv t.val) :
    coordOfSym g t c γs p = g t p c := rfl

/-- Recursively reconstructs the past prescription tuple $\Gamma_{0:t-1}$ generated by a
coordination strategy `d` along a cumulative common history prefix $c_t$. -/
def reconstructPrescHistory (d : CoordStrategy Priv InitComm Incr U T) :
    (t : ℕ) → t ≤ T → HistoryPrefix InitComm Incr t → PrescHistory Priv U t
  | 0, _, _ => PUnit.unit
  | t + 1, ht, (c, _) =>
      let γs := reconstructPrescHistory d t (Nat.le_of_succ_le ht) c
      (γs, d ⟨t, ht⟩ c γs)
@[simp, grind =]
lemma reconstructPrescHistory_zero (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T)
    (c : HistoryPrefix InitComm Incr 0) : reconstructPrescHistory d 0 h0 c = PUnit.unit := rfl
@[simp, grind =]
lemma reconstructPrescHistory_succ (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t + 1 ≤ T) (c : HistoryPrefix InitComm Incr t) (z : Incr t) :
    reconstructPrescHistory d (t + 1) ht (c, z) =
      (reconstructPrescHistory d t (Nat.le_of_succ_le ht) c,
       d ⟨t, ht⟩ c (reconstructPrescHistory d t (Nat.le_of_succ_le ht) c)) := rfl

/-- Converts a coordination strategy `d` into a behavioral strategy by reconstructing past
prescriptions from $c_t$ and evaluating $d_t(c_t, \Gamma_{0:t-1})$ at private observation $p_t$. -/
def symOfCoord (d : CoordStrategy Priv InitComm Incr U T) : AgentStrategy Priv InitComm Incr U T :=
  fun t p c ↦ d t c (reconstructPrescHistory d t.val (Nat.le_of_lt t.isLt) c) p
lemma symOfCoord_def (d : CoordStrategy Priv InitComm Incr U T) :
    symOfCoord d = fun t p c ↦ d t c (reconstructPrescHistory d t.val (Nat.le_of_lt t.isLt) c) p :=
  rfl
@[simp, grind =]
lemma symOfCoord_apply (d : CoordStrategy Priv InitComm Incr U T) (t : Fin T) (p : Priv t.val)
    (c : HistoryPrefix InitComm Incr t.val) :
    symOfCoord d t p c = d t c (reconstructPrescHistory d t.val (Nat.le_of_lt t.isLt) c) p := rfl
@[simp, grind =]
lemma symOfCoord_coordOfSym (g : AgentStrategy Priv InitComm Incr U T) :
    symOfCoord (coordOfSym g) = g := rfl
end StrategyTranslation
section Equivalence

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u} {T : ℕ}
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Along the support of `coordRollout M I d t ht`, the prescription history component equals
`reconstructPrescHistory d t ht` applied to the common history component. -/
theorem mem_support_coordRollout_prescHistory_eq (d : CoordStrategy Priv InitComm Incr U T)
    {t : ℕ} (ht : t ≤ T)
    {q : (X₀ × X × X) × (Priv t × Priv t) × HistoryPrefix InitComm Incr t × PrescHistory Priv U t}
    (hq : q ∈ (coordRollout M I d t ht).support) :
    q.2.2.2 = reconstructPrescHistory d t ht q.2.2.1 := by
  induction t with
  | zero => rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨x, -, rfl⟩; rfl
  | succ s ih =>
      rw [coordRollout_succ_eq_coordStageFullPMF_bind, PMF.mem_support_bind_iff] at hq
      rcases hq with ⟨⟨x, p, c, γs, u⟩, hxpc, hq⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨w, -, rfl⟩
      have hprev : (x, p, c, γs) ∈ (coordRollout M I d s (Nat.le_of_succ_le ht)).support :=
        ((mem_support_coordStageFullPMF M I d ⟨s, ht⟩ (x, p, c, γs, u)).mp hxpc).1
      have hγs := ih (Nat.le_of_succ_le ht) hprev
      dsimp only; rw [reconstructPrescHistory_succ, ← hγs]

/-- Projecting away the prescription history from `coordRollout` under `coordOfSym g` recovers the
symmetric behavioral `rollout` under `(g, g)` on arbitrary discrete spaces. -/
theorem coordRollout_coordOfSym_map (g : AgentStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t ≤ T) :
    (coordRollout M I (coordOfSym g) t ht).map (fun ⟨x, p, c, _⟩ ↦ (x, p, c)) =
      rollout M I g g t ht := by
  induction t with
  | zero => simp [PMF.map_comp, Function.comp_def]
  | succ s ih =>
      rw [coordRollout_succ, rollout_succ, ← ih (Nat.le_of_succ_le ht), PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun ⟨x, p, c, γs⟩ ↦ by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def])

/-- For any coordination strategy `d`, `coordRollout M I d t ht` is the pushforward of the symmetric
behavioral `rollout` under `symOfCoord d` appending `reconstructPrescHistory d t ht c`. -/
theorem coordRollout_eq_rollout_symOfCoord_map (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) :
    coordRollout M I d t ht =
      (rollout M I (symOfCoord d) (symOfCoord d) t ht).map
        (fun ⟨x, p, c⟩ ↦ (x, p, c, reconstructPrescHistory d t ht c)) := by
  induction t with
  | zero => simp [PMF.map_comp, Function.comp_def]
  | succ s ih =>
      rw [coordRollout_succ, ih (Nat.le_of_succ_le ht), rollout_succ, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun ⟨x, p, c⟩ ↦ by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def])

/-- Projecting away the prescription history from `coordRollout M I d t ht` yields `rollout` under
`symOfCoord d`. -/
theorem coordRollout_map_forget_presc (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) :
    (coordRollout M I d t ht).map (fun ⟨x, p, c, _⟩ ↦ (x, p, c)) =
      rollout M I (symOfCoord d) (symOfCoord d) t ht := by
  rw [coordRollout_eq_rollout_symOfCoord_map, PMF.map_comp]; exact PMF.map_id _

/-- Under `coordOfSym g`, the coordinator stage state-action marginal coincides with that of
`(g, g)`. -/
@[simp, grind =]
theorem coordStageStateActionPMF_coordOfSym (g : AgentStrategy Priv InitComm Incr U T) (t : Fin T) :
    coordStageStateActionPMF M I (coordOfSym g) t = stageStateActionPMF M I g g t := by
  rw [coordStageStateActionPMF_eq_coordRollout_bind, stageStateActionPMF_eq_rollout_bind,
    ← coordRollout_coordOfSym_map M I g t.val (Nat.le_of_lt t.isLt), PMF.bind_map]
  rfl

/-- Under `symOfCoord d`, the symmetric stage state-action marginal coincides with the coordinator's
stage state-action marginal under `d`. -/
@[simp, grind =]
theorem stageStateActionPMF_symOfCoord (d : CoordStrategy Priv InitComm Incr U T) (t : Fin T) :
    stageStateActionPMF M I (symOfCoord d) (symOfCoord d) t = coordStageStateActionPMF M I d t := by
  rw [coordStageStateActionPMF_eq_coordRollout_bind, stageStateActionPMF_eq_rollout_bind,
    coordRollout_eq_rollout_symOfCoord_map M I d t.val (Nat.le_of_lt t.isLt), PMF.bind_map]
  rfl

/-- Finite-space expected cost equivalence $J(g, g) = \mathcal{J}(\mathrm{coordOfSym}\,g)$. -/
theorem expectedCost_eq_coordExpectedCost_coordOfSym [Fintype X₀] [Fintype X] [Fintype U]
    (g : AgentStrategy Priv InitComm Incr U T) :
    expectedCost M I g g = coordExpectedCost M I (coordOfSym g) :=
  expectedCost_eq_coordExpectedCost_of_stageStateActionPMF_eq M I g g (coordOfSym g) fun t ↦
    (coordStageStateActionPMF_coordOfSym M I g t).symm
@[simp, grind =]
theorem coordExpectedCost_coordOfSym [Fintype X₀] [Fintype X] [Fintype U]
    (g : AgentStrategy Priv InitComm Incr U T) :
    coordExpectedCost M I (coordOfSym g) = expectedCost M I g g :=
  (expectedCost_eq_coordExpectedCost_coordOfSym M I g).symm

/-- Finite-space expected cost equivalence
$J(\mathrm{symOfCoord}\,d, \mathrm{symOfCoord}\,d) = \mathcal{J}(d)$. -/
@[simp, grind =]
theorem expectedCost_symOfCoord [Fintype X₀] [Fintype X] [Fintype U]
    (d : CoordStrategy Priv InitComm Incr U T) :
    expectedCost M I (symOfCoord d) (symOfCoord d) = coordExpectedCost M I d :=
  expectedCost_eq_coordExpectedCost_of_stageStateActionPMF_eq M I (symOfCoord d) (symOfCoord d) d
    (stageStateActionPMF_symOfCoord M I d)

/-- General discrete-space expected cost in `ℝ≥0∞` of a coordination strategy `d`. -/
noncomputable def coordENNRealExpectedCost (d : CoordStrategy Priv InitComm Incr U T) : ℝ≥0∞ :=
  ∑ t : Fin T, ∑' xu : (X₀ × X × X) × (U × U),
    coordStageStateActionPMF M I d t xu * ENNReal.ofReal (M.stageCost t.val xu.1 xu.2)
lemma coordENNRealExpectedCost_def (d : CoordStrategy Priv InitComm Incr U T) :
    coordENNRealExpectedCost M I d = ∑ t : Fin T, ∑' xu : (X₀ × X × X) × (U × U),
      coordStageStateActionPMF M I d t xu * ENNReal.ofReal (M.stageCost t.val xu.1 xu.2) := rfl
@[simp, grind =]
theorem coordENNRealExpectedCost_coordOfSym (g : AgentStrategy Priv InitComm Incr U T) :
    coordENNRealExpectedCost M I (coordOfSym g) = ennrealExpectedCost M I g g := by
  simp only [coordENNRealExpectedCost_def, ennrealExpectedCost_def,
    coordStageStateActionPMF_coordOfSym]
@[simp, grind =]
theorem ennrealExpectedCost_symOfCoord (d : CoordStrategy Priv InitComm Incr U T) :
    ennrealExpectedCost M I (symOfCoord d) (symOfCoord d) = coordENNRealExpectedCost M I d := by
  simp only [coordENNRealExpectedCost_def, ennrealExpectedCost_def, stageStateActionPMF_symOfCoord]

/-- The set of achievable symmetric expected costs coincides with that of coordinator strategies. -/
theorem range_expectedCost_sym_eq_range_coordExpectedCost [Fintype X₀] [Fintype X] [Fintype U] :
    (Set.range fun g : AgentStrategy Priv InitComm Incr U T ↦ expectedCost M I g g) =
      Set.range (coordExpectedCost M I (T := T)) := by
  ext v
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨coordOfSym g, (coordExpectedCost_coordOfSym M I g).trans hg⟩,
    fun ⟨d, hd⟩ ↦ ⟨symOfCoord d, (expectedCost_symOfCoord M I d).trans hd⟩⟩

/-- `coordOfSym g` is optimal among coordinator strategies iff `g` is optimal symmetric. -/
theorem isOptimalCoord_coordOfSym_iff [Fintype X₀] [Fintype X] [Fintype U]
    {g : AgentStrategy Priv InitComm Incr U T} :
    IsOptimalCoord M I (coordOfSym g) ↔ IsOptimalSymmetric M I g := by
  rw [isOptimalCoord_iff, isOptimalSymmetric_iff]
  refine ⟨fun hd h ↦ by simpa only [coordExpectedCost_coordOfSym] using hd (coordOfSym h),
    fun hg d' ↦ ?_⟩
  rw [coordExpectedCost_coordOfSym, ← expectedCost_symOfCoord M I d']; exact hg (symOfCoord d')

/-- `symOfCoord d` is optimal symmetric iff `d` is an optimal coordinator strategy. -/
theorem isOptimalSymmetric_symOfCoord_iff [Fintype X₀] [Fintype X] [Fintype U]
    {d : CoordStrategy Priv InitComm Incr U T} :
    IsOptimalSymmetric M I (symOfCoord d) ↔ IsOptimalCoord M I d := by
  rw [isOptimalCoord_iff, isOptimalSymmetric_iff]
  refine ⟨fun hg d' ↦ ?_, fun hd h ↦ ?_⟩
  · rw [← expectedCost_symOfCoord M I d, ← expectedCost_symOfCoord M I d']; exact hg (symOfCoord d')
  · rw [expectedCost_symOfCoord M I d, expectedCost_eq_coordExpectedCost_coordOfSym M I h]
    exact hd (coordOfSym h)

/-- Optimal symmetric strategies and optimal coordination strategies achieve equal expected cost. -/
theorem optimalExpectedCost_eq_optimalCoordExpectedCost [Fintype X₀] [Fintype X] [Fintype U]
    {g : AgentStrategy Priv InitComm Incr U T} {d : CoordStrategy Priv InitComm Incr U T}
    (hg : IsOptimalSymmetric M I g) (hd : IsOptimalCoord M I d) :
    expectedCost M I g g = coordExpectedCost M I d := by
  rw [expectedCost_eq_coordExpectedCost_coordOfSym M I g]
  exact ((isOptimalCoord_coordOfSym_iff M I).mpr hg).coordExpectedCost_eq hd
end Equivalence

/-! ### Coordinator Conditional Belief and Strategy-Independent Bayesian Update -/

/-- Underlying state-observation pair $(X_t, P_t) \in (\mathcal{X}^0 \times \mathcal{X}^2) \times
(\mathcal{P}_t \times \mathcal{P}_t)$ tracked by the coordinator at step $t$. -/
abbrev BeliefState (X₀ X : Type*) (Priv : ℕ → Type*) (t : ℕ) : Type _ :=
  (X₀ × X × X) × (Priv t × Priv t)

/-- Coordinator belief space $\Delta((\mathcal{X}^0 \times \mathcal{X}^2) \times
(\mathcal{P}_t \times \mathcal{P}_t))$ at step $t$. -/
abbrev CoordBelief (X₀ X : Type*) (Priv : ℕ → Type*) (t : ℕ) : Type _ :=
  PMF (BeliefState X₀ X Priv t)
private lemma dite_normalize_apply_of_ne_zero {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α)
    (h : s ≠ 0) (hs_eq : ∑' a, f a = s) (a : α) :
    (@dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt)) a = f a * s⁻¹ := by
  split_ifs; rw [PMF.normalize_apply, hs_eq]
private lemma dite_normalize_of_eq_zero {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α) (h : s = 0) :
    @dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt) = dflt := by
  split_ifs with h0
  · exact absurd h h0
  · rfl
private lemma dite_normalize_mul {α : Type*} (f : α → ℝ≥0∞) {s : ℝ≥0∞}
    (hs0 : s ≠ 0 → ∑' a, f a ≠ 0) (hstop : s ≠ 0 → ∑' a, f a ≠ ∞) (dflt : PMF α)
    (hs_eq : ∑' a, f a = s) (hs_top : s ≠ ∞) (a : α) :
    (@dite (PMF α) (s ≠ 0) (Classical.propDecidable _)
      (fun h0 ↦ PMF.normalize f (hs0 h0) (hstop h0)) (fun _ ↦ dflt)) a * s = f a := by
  by_cases h : s = 0
  · rw [dite_normalize_of_eq_zero f hs0 hstop dflt h, h, mul_zero,
      tsum_eq_zero_iff.mp (hs_eq.trans h) a]
  · rw [dite_normalize_apply_of_ne_zero f hs0 hstop dflt h hs_eq a, mul_assoc,
      ENNReal.inv_mul_cancel h hs_top, mul_one]
section BeliefUpdate

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u} {T : ℕ}
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Distribution of the initial common observation $C_1 = \mathrm{initComm}(X_1)$, independent of
any strategy or horizon. -/
noncomputable def initCommPMF : PMF InitComm := M.initStatePMF.map I.initComm
lemma initCommPMF_def : initCommPMF M I = M.initStatePMF.map I.initComm := rfl

/-- Joint distribution of $((X_1, P_1), C_1)$ at initial step $t = 0$. -/
noncomputable def initBeliefCommPMF : PMF (BeliefState X₀ X Priv 0 × InitComm) :=
  M.initStatePMF.map fun x ↦ ((x, (I.initPriv₁ x, I.initPriv₂ x)), I.initComm x)
lemma initBeliefCommPMF_def :
    initBeliefCommPMF M I =
      M.initStatePMF.map fun x ↦ ((x, (I.initPriv₁ x, I.initPriv₂ x)), I.initComm x) := rfl
lemma tsum_initBeliefCommPMF_eq_initCommPMF (c₀ : InitComm) :
    (∑' xp : BeliefState X₀ X Priv 0, initBeliefCommPMF M I (xp, c₀)) = initCommPMF M I c₀ := by
  have hsnd : (initBeliefCommPMF M I).map Prod.snd = initCommPMF M I := by
    simp [initBeliefCommPMF_def, initCommPMF_def, PMF.map_comp, Function.comp_def]
  rw [← PMF.map_snd_apply, hsnd]

/-- Initial coordinator belief $\Pi_1(\cdot) = \mathbb{P}(X_1 = \cdot, P_1 = \cdot \mid C_1 = c_0)$
at step $t = 0$, independent of any coordination strategy or horizon. -/
noncomputable def initCoordBelief (c₀ : InitComm) : CoordBelief X₀ X Priv 0 :=
  @dite (CoordBelief X₀ X Priv 0) (initCommPMF M I c₀ ≠ 0) (Classical.propDecidable _)
    (fun hc ↦ PMF.normalize (fun xp ↦ initBeliefCommPMF M I (xp, c₀))
      (by rwa [tsum_initBeliefCommPMF_eq_initCommPMF])
      (by rw [tsum_initBeliefCommPMF_eq_initCommPMF]; exact (initCommPMF M I).apply_ne_top c₀))
    (fun _ ↦ (initBeliefCommPMF M I).map Prod.fst)
lemma initCoordBelief_apply_of_ne_zero {c₀ : InitComm} (hc : initCommPMF M I c₀ ≠ 0)
    (xp : BeliefState X₀ X Priv 0) :
    initCoordBelief M I c₀ xp = initBeliefCommPMF M I (xp, c₀) * (initCommPMF M I c₀)⁻¹ :=
  dite_normalize_apply_of_ne_zero _ _ _ _ hc (tsum_initBeliefCommPMF_eq_initCommPMF M I c₀) xp
lemma initCoordBelief_of_eq_zero {c₀ : InitComm} (hc : initCommPMF M I c₀ = 0) :
    initCoordBelief M I c₀ = (initBeliefCommPMF M I).map Prod.fst :=
  dite_normalize_of_eq_zero _ _ _ _ hc
lemma initCoordBelief_mul_initCommPMF (c₀ : InitComm) (xp : BeliefState X₀ X Priv 0) :
    initCoordBelief M I c₀ xp * initCommPMF M I c₀ = initBeliefCommPMF M I (xp, c₀) :=
  dite_normalize_mul _ _ _ _ (tsum_initBeliefCommPMF_eq_initCommPMF M I c₀)
    ((initCommPMF M I).apply_ne_top c₀) xp

/-- Marginal `PMF` of the coordinator's observable pair $(C_t, \Gamma_{0:t-1})$ at step $t \le T$
under coordination strategy `d`. -/
noncomputable def coordObsPMF (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    PMF (HistoryPrefix InitComm Incr t × PrescHistory Priv U t) :=
  (coordRollout M I d t ht).map fun ⟨_, _, c, γs⟩ ↦ (c, γs)
lemma coordObsPMF_def (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    coordObsPMF M I d t ht = (coordRollout M I d t ht).map fun ⟨_, _, c, γs⟩ ↦ (c, γs) := rfl

/-- Marginal `PMF` of the common history prefix $C_t$ at step $t \le T$ under strategy `d`. -/
noncomputable def coordCommPMF (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    PMF (HistoryPrefix InitComm Incr t) :=
  (coordRollout M I d t ht).map fun ⟨_, _, c, _⟩ ↦ c
lemma coordCommPMF_def (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) :
    coordCommPMF M I d t ht = (coordRollout M I d t ht).map fun ⟨_, _, c, _⟩ ↦ c := rfl
lemma coordObsPMF_eq_coordCommPMF_map (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t ≤ T) :
    coordObsPMF M I d t ht =
      (coordCommPMF M I d t ht).map fun c ↦ (c, reconstructPrescHistory d t ht c) := by
  rw [coordObsPMF_def, coordCommPMF_def, coordRollout_eq_rollout_symOfCoord_map M I d t ht]
  simp [PMF.map_comp, Function.comp_def]
lemma coordObsPMF_apply_reconstructPrescHistory (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) :
    coordObsPMF M I d t ht (c, reconstructPrescHistory d t ht c) = coordCommPMF M I d t ht c := by
  rw [coordObsPMF_eq_coordCommPMF_map]
  exact pmf_map_injective_apply _ (fun _ _ h ↦ (Prod.mk.inj h).1) c
lemma coordObsPMF_apply_of_ne_reconstructPrescHistory (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) {γs : PrescHistory Priv U t}
    (hγs : γs ≠ reconstructPrescHistory d t ht c) : coordObsPMF M I d t ht (c, γs) = 0 := by
  rw [coordObsPMF_eq_coordCommPMF_map]
  exact pmf_map_eq_zero_of_forall_ne _ fun _ h ↦
    hγs ((Prod.mk.inj h).2.trans (congrArg _ (Prod.mk.inj h).1.symm))
theorem mem_support_coordObsPMF_prescHistory_eq (d : CoordStrategy Priv InitComm Incr U T)
    {t : ℕ} (ht : t ≤ T) {cγs : HistoryPrefix InitComm Incr t × PrescHistory Priv U t}
    (h : cγs ∈ (coordObsPMF M I d t ht).support) :
    cγs.2 = reconstructPrescHistory d t ht cγs.1 := by
  rcases (PMF.mem_support_map_iff _ _ _).mp h with ⟨q, hq, rfl⟩
  exact mem_support_coordRollout_prescHistory_eq M I d ht hq
lemma mem_support_coordCommPMF_iff_coordObsPMF (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) :
    c ∈ (coordCommPMF M I d t ht).support ↔
      (c, reconstructPrescHistory d t ht c) ∈ (coordObsPMF M I d t ht).support := by
  simp only [PMF.mem_support_iff, coordObsPMF_apply_reconstructPrescHistory]
lemma coordObsPMF_apply (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (cγs : HistoryPrefix InitComm Incr t × PrescHistory Priv U t) :
    coordObsPMF M I d t ht cγs =
      ∑' xp : BeliefState X₀ X Priv t, coordRollout M I d t ht (xp.1, xp.2, cγs.1, cγs.2) := by
  classical
  let e : BeliefState X₀ X Priv t × (HistoryPrefix InitComm Incr t × PrescHistory Priv U t) ≃
      (X₀ × X × X) × (Priv t × Priv t) × HistoryPrefix InitComm Incr t × PrescHistory Priv U t :=
    ⟨fun q ↦ (q.1.1, q.1.2, q.2.1, q.2.2), fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [coordObsPMF_def, PMF.map_apply, ← Equiv.tsum_eq e, tsum_prod']
  refine tsum_congr fun xp ↦ ?_
  rw [tsum_eq_single cγs (fun cγs' hne ↦ by simp [e, hne.symm])]
  simp [e]
lemma tsum_coordRollout_slice_eq_coordObsPMF (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) :
    (∑' xp : BeliefState X₀ X Priv t, coordRollout M I d t ht (xp.1, xp.2, c, γs)) =
      coordObsPMF M I d t ht (c, γs) :=
  (coordObsPMF_apply M I d t ht (c, γs)).symm
lemma coordObsPMF_zero (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T) :
    coordObsPMF M I d 0 h0 = (initCommPMF M I).map fun c₀ ↦ (c₀, PUnit.unit) := by
  simp [coordObsPMF_def, initCommPMF_def, PMF.map_comp, Function.comp_def]
@[grind =]
lemma coordObsPMF_zero_apply (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T)
    (c₀ : InitComm) (u : PrescHistory Priv U 0) :
    coordObsPMF M I d 0 h0 (c₀, u) = initCommPMF M I c₀ := by
  cases u; rw [coordObsPMF_zero]
  exact pmf_map_injective_apply _ (fun _ _ h ↦ (Prod.mk.inj h).1) c₀
@[simp, grind =]
lemma coordCommPMF_zero (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T) :
    coordCommPMF M I d 0 h0 = initCommPMF M I := by
  simp [coordCommPMF_def, initCommPMF_def, PMF.map_comp, Function.comp_def]

/-- Coordinator's conditional belief $\Pi_t(x, p) = \mathbb{P}(X_t = x, P_t = p \mid C_t = c,
\Gamma_{0:t-1} = \gamma_s)$ at step $t \le T$, normalized from `coordRollout` when the observation
probability is nonzero and falling back to the unconditional state-private marginal otherwise. -/
noncomputable def coordBelief (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t) : CoordBelief X₀ X Priv t :=
  @dite (CoordBelief X₀ X Priv t) (coordObsPMF M I d t ht (c, γs) ≠ 0) (Classical.propDecidable _)
    (fun h ↦ PMF.normalize
      (fun xp : BeliefState X₀ X Priv t ↦ coordRollout M I d t ht (xp.1, xp.2, c, γs))
      (by rwa [tsum_coordRollout_slice_eq_coordObsPMF])
      (by rw [tsum_coordRollout_slice_eq_coordObsPMF]
          exact (coordObsPMF M I d t ht).apply_ne_top (c, γs)))
    (fun _ ↦ (coordRollout M I d t ht).map fun ⟨x, p, _, _⟩ ↦ (x, p))

/-- Bayesian posterior formula for `coordBelief` at any reachable coordinator observation. -/
theorem coordBelief_apply_of_ne_zero (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (h : coordObsPMF M I d t ht (c, γs) ≠ 0) (xp : BeliefState X₀ X Priv t) :
    coordBelief M I d t ht c γs xp =
      coordRollout M I d t ht (xp.1, xp.2, c, γs) * (coordObsPMF M I d t ht (c, γs))⁻¹ :=
  dite_normalize_apply_of_ne_zero _ _ _ _ h
    (tsum_coordRollout_slice_eq_coordObsPMF M I d t ht c γs) xp
lemma coordBelief_of_eq_zero (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (h : coordObsPMF M I d t ht (c, γs) = 0) :
    coordBelief M I d t ht c γs = (coordRollout M I d t ht).map fun ⟨x, p, _, _⟩ ↦ (x, p) :=
  dite_normalize_of_eq_zero _ _ _ _ h

/-- Unconditional product identity $\Pi_t(x, p \mid c, \gamma_s) \cdot \mathbb{P}(c, \gamma_s) =
\mathbb{P}(x, p, c, \gamma_s)$ for all $(c, \gamma_s)$ and $(x, p)$. -/
theorem coordBelief_mul_coordObsPMF (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    (c : HistoryPrefix InitComm Incr t) (γs : PrescHistory Priv U t)
    (xp : BeliefState X₀ X Priv t) :
    coordBelief M I d t ht c γs xp * coordObsPMF M I d t ht (c, γs) =
      coordRollout M I d t ht (xp.1, xp.2, c, γs) :=
  dite_normalize_mul _ _ _ _ (tsum_coordRollout_slice_eq_coordObsPMF M I d t ht c γs)
    ((coordObsPMF M I d t ht).apply_ne_top (c, γs)) xp
lemma mem_support_coordBelief_iff (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T)
    {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (h : coordObsPMF M I d t ht (c, γs) ≠ 0) (xp : BeliefState X₀ X Priv t) :
    xp ∈ (coordBelief M I d t ht c γs).support ↔
      (xp.1, xp.2, c, γs) ∈ (coordRollout M I d t ht).support := by
  rw [PMF.mem_support_iff, PMF.mem_support_iff, coordBelief_apply_of_ne_zero M I d t ht h xp,
    mul_ne_zero_iff, ENNReal.inv_ne_zero]
  exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, (coordObsPMF M I d t ht).apply_ne_top (c, γs)⟩⟩

/-- Law of total probability disintegrating `coordRollout` over `coordObsPMF` and `coordBelief`. -/
theorem coordRollout_eq_coordObsPMF_bind (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t ≤ T) :
    coordRollout M I d t ht =
      (coordObsPMF M I d t ht).bind fun ⟨c, γs⟩ ↦
        (coordBelief M I d t ht c γs).map fun ⟨x, p⟩ ↦ (x, p, c, γs) := by
  classical
  ext ⟨x, p, c, γs⟩
  rw [PMF.bind_apply, tsum_eq_single (c, γs)]
  · rw [pmf_map_injective_apply (coordBelief M I d t ht c γs) (f := fun q ↦ (q.1, q.2, c, γs))
        (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (x, p),
      mul_comm, coordBelief_mul_coordObsPMF]
  · rintro ⟨c', γs'⟩ hcγs'
    rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hcγs' (by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1.symm h.2.2.2.symm), mul_zero]
@[simp, grind =]
lemma coordBelief_zero (d : CoordStrategy Priv InitComm Incr U T) (h0 : 0 ≤ T)
    (c₀ : InitComm) (u : PrescHistory Priv U 0) :
    coordBelief M I d 0 h0 c₀ u = initCoordBelief M I c₀ := by
  cases u
  have hslice : ∀ xp : BeliefState X₀ X Priv 0,
      coordRollout M I d 0 h0 (xp.1, xp.2, c₀, PUnit.unit) = initBeliefCommPMF M I (xp, c₀) := by
    intro xp
    have hrel : coordRollout M I d 0 h0 =
        (initBeliefCommPMF M I).map fun q ↦ (q.1.1, q.1.2, q.2, PUnit.unit) := by
      simp [initBeliefCommPMF_def, PMF.map_comp, Function.comp_def]
    rw [hrel]
    exact pmf_map_injective_apply (initBeliefCommPMF M I)
      (f := fun q ↦ (q.1.1, q.1.2, q.2, PUnit.unit))
      (fun _ _ h ↦ Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1) (xp, c₀)
  have hfst : ((coordRollout M I d 0 h0).map fun ⟨x, p, _, _⟩ ↦ (x, p)) =
      (initBeliefCommPMF M I).map Prod.fst := by
    simp [initBeliefCommPMF_def, PMF.map_comp, Function.comp_def]
  have hobs := coordObsPMF_zero_apply M I d h0 c₀ PUnit.unit
  by_cases hc : initCommPMF M I c₀ = 0
  · rw [coordBelief_of_eq_zero M I d 0 h0 (hobs.trans hc), initCoordBelief_of_eq_zero M I hc, hfst]
  · ext xp
    rw [coordBelief_apply_of_ne_zero M I d 0 h0 (hobs.symm ▸ hc) xp,
      initCoordBelief_apply_of_ne_zero M I hc xp, hslice xp, hobs]

/-- One-step state-action distribution of $(X_t, U_t)$ induced by any belief $\pi_t$ and
prescription $\gamma_t$ via independent agent action sampling $U^i_t \sim \gamma_t(P^i_t)$. -/
noncomputable def stepStateActionPMF {t : ℕ} (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) : PMF ((X₀ × X × X) × (U × U)) :=
  π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).map fun u₂ ↦ (x, (u₁, u₂))
lemma stepStateActionPMF_def {t : ℕ} (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepStateActionPMF π γ =
      π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).map fun u₂ ↦ (x, (u₁, u₂)) := rfl
lemma stepStateActionPMF_apply {t : ℕ} (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t)
    (xu : (X₀ × X × X) × (U × U)) :
    stepStateActionPMF π γ xu =
      ∑' p : Priv t × Priv t, π (xu.1, p) * γ p.1 xu.2.1 * γ p.2 xu.2.2 := by
  classical
  rw [stepStateActionPMF_def, PMF.bind_apply, tsum_prod', tsum_eq_single xu.1]
  · refine tsum_congr fun p ↦ ?_
    dsimp only; rw [PMF.bind_apply, tsum_eq_single xu.2.1]
    · rw [pmf_map_injective_apply _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2) xu.2.2,
        mul_assoc]
    · intro u₁ hu₁
      rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hu₁ (Prod.mk.inj (Prod.mk.inj h).2).1.symm,
        mul_zero]
  · intro x hx
    refine tsum_eq_zero_iff.mpr fun p ↦ ?_
    dsimp only; rw [PMF.bind_apply]
    have h0 : ∑' u₁, γ p.1 u₁ * ((γ p.2).map fun u₂ ↦ (x, (u₁, u₂))) xu = 0 :=
      tsum_eq_zero_iff.mpr fun u₁ ↦ by
        rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hx (Prod.mk.inj h).1.symm, mul_zero]
    rw [h0, mul_zero]

/-- Deterministic one-step state, private-information, and common-increment transition map from
$(x, p, u, w)$ at step $t$. -/
def stepTransitionTuple (t : ℕ) (x : X₀ × X × X) (p : Priv t × Priv t) (u : U × U)
    (w : W₀ × W × W) : BeliefState X₀ X Priv (t + 1) × Incr t :=
  ((M.nextJointState t x u w, (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w)),
   I.stepIncr t x p u w)
lemma stepTransitionTuple_def (t : ℕ) (x : X₀ × X × X) (p : Priv t × Priv t) (u : U × U)
    (w : W₀ × W × W) :
    stepTransitionTuple M I t x p u w =
      ((M.nextJointState t x u w, (I.stepPriv₁ t x p u w, I.stepPriv₂ t x p u w)),
       I.stepIncr t x p u w) := rfl

/-- Full one-step joint distribution of $((X_t, P_t), U_t, (X_{t+1}, P_{t+1}), Z_{t+1})$ induced
from belief $\pi_t$ and prescription $\gamma_t$. -/
noncomputable def stepJointPMF (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    PMF (BeliefState X₀ X Priv t × (U × U) × BeliefState X₀ X Priv (t + 1) × Incr t) :=
  π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).bind fun u₂ ↦
    M.distPMF.map fun w ↦ ((x, p), (u₁, u₂), stepTransitionTuple M I t x p (u₁, u₂) w)
lemma stepJointPMF_def (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepJointPMF M I t π γ = π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).bind fun u₂ ↦
      M.distPMF.map fun w ↦ ((x, p), (u₁, u₂), stepTransitionTuple M I t x p (u₁, u₂) w) := rfl

/-- Strategy-independent one-step joint transition distribution of $((X_{t+1}, P_{t+1}), Z_{t+1})$
from belief $\pi_t$ and prescription $\gamma_t$. -/
noncomputable def stepNextPMF (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    PMF (BeliefState X₀ X Priv (t + 1) × Incr t) :=
  π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).bind fun u₂ ↦
    M.distPMF.map (stepTransitionTuple M I t x p (u₁, u₂))
lemma stepNextPMF_def (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepNextPMF M I t π γ = π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).bind fun u₂ ↦
      M.distPMF.map (stepTransitionTuple M I t x p (u₁, u₂)) := rfl
lemma stepJointPMF_map_stateAction (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) :
    (stepJointPMF M I t π γ).map (fun ⟨xp, u, _, _⟩ ↦ (xp.1, u)) = stepStateActionPMF π γ := by
  simp only [stepJointPMF_def, stepStateActionPMF_def, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  refine congrArg _ (funext fun ⟨x, p⟩ ↦ congrArg _ (funext fun u₁ ↦ ?_))
  rw [← PMF.bind_pure_comp]
  exact congrArg _ (funext fun u₂ ↦ M.distPMF.map_const (x, (u₁, u₂)))
lemma stepJointPMF_map_next (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    (stepJointPMF M I t π γ).map (fun ⟨_, _, xp', z⟩ ↦ (xp', z)) = stepNextPMF M I t π γ := by
  simp [stepJointPMF_def, stepNextPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Marginal distribution of the common-information increment $Z_{t+1}$ induced from belief
$\pi_t$ and prescription $\gamma_t$. -/
noncomputable def stepIncrPMF (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    PMF (Incr t) := (stepNextPMF M I t π γ).map Prod.snd
lemma stepIncrPMF_def (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepIncrPMF M I t π γ = (stepNextPMF M I t π γ).map Prod.snd := rfl
lemma stepIncrPMF_apply (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t)
    (z : Incr t) :
    stepIncrPMF M I t π γ z =
      ∑' xp' : BeliefState X₀ X Priv (t + 1), stepNextPMF M I t π γ (xp', z) :=
  PMF.map_snd_apply (stepNextPMF M I t π γ) z
lemma stepIncrPMF_eq_bind (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepIncrPMF M I t π γ = π.bind fun ⟨x, p⟩ ↦ (γ p.1).bind fun u₁ ↦ (γ p.2).bind fun u₂ ↦
      M.distPMF.map fun w ↦ I.stepIncr t x p (u₁, u₂) w := by
  simp [stepIncrPMF_def, stepNextPMF_def, stepTransitionTuple_def, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

/-- Strategy-independent Bayesian belief update transformation $\eta_t(\pi_t, \gamma_t, z_{t+1})$
mapping current belief $\pi_t$, prescription $\gamma_t$, and common-information increment $z_{t+1}$
to the updated belief $\pi_{t+1}$. -/
noncomputable def beliefUpdate (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) (z : Incr t) : CoordBelief X₀ X Priv (t + 1) :=
  @dite (CoordBelief X₀ X Priv (t + 1)) (stepIncrPMF M I t π γ z ≠ 0) (Classical.propDecidable _)
    (fun h ↦ PMF.normalize
      (fun xp' : BeliefState X₀ X Priv (t + 1) ↦ stepNextPMF M I t π γ (xp', z))
      (by rwa [← stepIncrPMF_apply])
      (by rw [← stepIncrPMF_apply]; exact (stepIncrPMF M I t π γ).apply_ne_top z))
    (fun _ ↦ (stepNextPMF M I t π γ).map Prod.fst)

/-- Bayesian posterior formula for `beliefUpdate` when $z_{t+1}$ has nonzero probability. -/
theorem beliefUpdate_apply_of_ne_zero (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) {z : Incr t} (h : stepIncrPMF M I t π γ z ≠ 0)
    (xp' : BeliefState X₀ X Priv (t + 1)) :
    beliefUpdate M I t π γ z xp' =
      stepNextPMF M I t π γ (xp', z) * (stepIncrPMF M I t π γ z)⁻¹ :=
  dite_normalize_apply_of_ne_zero _ _ _ _ h (stepIncrPMF_apply M I t π γ z).symm xp'
lemma beliefUpdate_of_eq_zero (t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t)
    {z : Incr t} (h : stepIncrPMF M I t π γ z = 0) :
    beliefUpdate M I t π γ z = (stepNextPMF M I t π γ).map Prod.fst :=
  dite_normalize_of_eq_zero _ _ _ _ h

/-- Unconditional product law $\eta_t(\pi_t, \gamma_t, z)(x', p') \cdot \mathbb{P}(Z_{t+1} = z) =
\mathbb{P}((X_{t+1}, P_{t+1}) = (x', p'), Z_{t+1} = z)$ for all $\pi_t, \gamma_t, z, (x', p')$. -/
theorem beliefUpdate_mul_stepIncrPMF (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) (z : Incr t) (xp' : BeliefState X₀ X Priv (t + 1)) :
    beliefUpdate M I t π γ z xp' * stepIncrPMF M I t π γ z = stepNextPMF M I t π γ (xp', z) :=
  dite_normalize_mul _ _ _ _ (stepIncrPMF_apply M I t π γ z).symm
    ((stepIncrPMF M I t π γ).apply_ne_top z) xp'
lemma mem_support_beliefUpdate_iff (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) {z : Incr t} (h : stepIncrPMF M I t π γ z ≠ 0)
    (xp' : BeliefState X₀ X Priv (t + 1)) :
    xp' ∈ (beliefUpdate M I t π γ z).support ↔ (xp', z) ∈ (stepNextPMF M I t π γ).support := by
  rw [PMF.mem_support_iff, PMF.mem_support_iff, beliefUpdate_apply_of_ne_zero M I t π γ h xp',
    mul_ne_zero_iff, ENNReal.inv_ne_zero]
  exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, (stepIncrPMF M I t π γ).apply_ne_top z⟩⟩

/-- Disintegration of `stepNextPMF` into `stepIncrPMF` and `beliefUpdate`. -/
theorem stepNextPMF_eq_stepIncrPMF_bind (t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) :
    stepNextPMF M I t π γ =
      (stepIncrPMF M I t π γ).bind fun z ↦ (beliefUpdate M I t π γ z).map fun xp' ↦ (xp', z) := by
  classical
  ext ⟨xp', z⟩
  rw [PMF.bind_apply, tsum_eq_single z]
  · rw [pmf_map_injective_apply _ (fun _ _ h ↦ (Prod.mk.inj h).1) xp', mul_comm,
      beliefUpdate_mul_stepIncrPMF]
  · intro z' hz'
    rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hz' (Prod.mk.inj h).2.symm, mul_zero]

/-- Disintegration of `coordStageStateActionPMF` over `coordObsPMF` and `stepStateActionPMF`. -/
theorem coordStageStateActionPMF_eq_coordObsPMF_bind (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    coordStageStateActionPMF M I d t =
      (coordObsPMF M I d t.val (Nat.le_of_lt t.isLt)).bind fun ⟨c, γs⟩ ↦
        stepStateActionPMF (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs) (d t c γs) := by
  rw [coordStageStateActionPMF_eq_coordRollout_bind,
    coordRollout_eq_coordObsPMF_bind M I d t.val (Nat.le_of_lt t.isLt), PMF.bind_bind]
  exact congrArg _ (funext fun ⟨c, γs⟩ ↦ by
    simp [stepStateActionPMF_def, PMF.bind_map, Function.comp_def])

/-- Disintegration of `coordStageStateActionPMF` over `coordCommPMF` via
`reconstructPrescHistory`. -/
theorem coordStageStateActionPMF_eq_coordCommPMF_bind (d : CoordStrategy Priv InitComm Incr U T)
    (t : Fin T) :
    coordStageStateActionPMF M I d t =
      (coordCommPMF M I d t.val (Nat.le_of_lt t.isLt)).bind fun c ↦
        let γs := reconstructPrescHistory d t.val (Nat.le_of_lt t.isLt) c
        stepStateActionPMF (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs) (d t c γs) := by
  rw [coordStageStateActionPMF_eq_coordObsPMF_bind, coordObsPMF_eq_coordCommPMF_map, PMF.bind_map]
  rfl

/-- One-step disintegration of `coordRollout` at step $t + 1$ over step-$t$ observations and
`stepNextPMF`. -/
theorem coordRollout_succ_eq_coordObsPMF_bind (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) (ht : t + 1 ≤ T) :
    coordRollout M I d (t + 1) ht =
      (coordObsPMF M I d t (Nat.le_of_succ_le ht)).bind fun ⟨c, γs⟩ ↦
        let γ := d ⟨t, ht⟩ c γs
        (stepNextPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs) γ).map
          fun ⟨⟨x', p'⟩, z⟩ ↦ (x', p', (c, z), (γs, γ)) := by
  rw [coordRollout_succ, coordRollout_eq_coordObsPMF_bind M I d t (Nat.le_of_succ_le ht),
    PMF.bind_bind]
  refine congrArg _ (funext fun ⟨c, γs⟩ ↦ ?_)
  simp [stepNextPMF_def, stepTransitionTuple_def, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
lemma coordRollout_succ_apply_presc (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t + 1 ≤ T) (xp' : BeliefState X₀ X Priv (t + 1)) (c : HistoryPrefix InitComm Incr t)
    (z : Incr t) (γs : PrescHistory Priv U t) :
    coordRollout M I d (t + 1) ht (xp'.1, xp'.2, (c, z), (γs, d ⟨t, ht⟩ c γs)) =
      stepNextPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs)
        (d ⟨t, ht⟩ c γs) (xp', z) *
        coordObsPMF M I d t (Nat.le_of_succ_le ht) (c, γs) := by
  classical
  rw [coordRollout_succ_eq_coordObsPMF_bind, PMF.bind_apply, tsum_eq_single (c, γs)]
  · rw [pmf_map_injective_apply
        (stepNextPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs) (d ⟨t, ht⟩ c γs))
        (f := fun q ↦ (q.1.1, q.1.2, (c, q.2), (γs, d ⟨t, ht⟩ c γs)))
        (fun q₁ q₂ h ↦ by
          rcases q₁ with ⟨⟨_, _⟩, _⟩; rcases q₂ with ⟨⟨_, _⟩, _⟩
          simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2.1.2⟩) (xp', z), mul_comm]
  · intro cγs' hcγs'
    rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ hcγs' (by
      rcases cγs' with ⟨c', γs'⟩
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.2.1.1.symm, h.2.2.2.1.symm⟩), mul_zero]
lemma coordRollout_succ_apply_of_ne (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t + 1 ≤ T) (xp' : BeliefState X₀ X Priv (t + 1)) (c : HistoryPrefix InitComm Incr t)
    (z : Incr t) (γs : PrescHistory Priv U t) {γ : Prescription Priv U t}
    (hγ : γ ≠ d ⟨t, ht⟩ c γs) :
    coordRollout M I d (t + 1) ht (xp'.1, xp'.2, (c, z), (γs, γ)) = 0 := by
  rw [coordRollout_succ_eq_coordObsPMF_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun cγs' ↦ ?_
  rw [pmf_map_eq_zero_of_forall_ne _ fun _ h ↦ by
    rcases cγs' with ⟨c', γs'⟩; simp only [Prod.mk.injEq] at h
    rcases h with ⟨-, -, ⟨rfl, -⟩, rfl, hγ'⟩; exact hγ hγ', mul_zero]
lemma coordObsPMF_succ_apply_presc (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t + 1 ≤ T) (c : HistoryPrefix InitComm Incr t) (z : Incr t) (γs : PrescHistory Priv U t) :
    coordObsPMF M I d (t + 1) ht ((c, z), (γs, d ⟨t, ht⟩ c γs)) =
      stepIncrPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs)
        (d ⟨t, ht⟩ c γs) z * coordObsPMF M I d t (Nat.le_of_succ_le ht) (c, γs) := by
  rw [coordObsPMF_apply]
  refine (tsum_congr fun xp' ↦ coordRollout_succ_apply_presc M I d t ht xp' c z γs).trans ?_
  rw [ENNReal.tsum_mul_right, ← stepIncrPMF_apply]
lemma coordObsPMF_succ_apply_of_ne (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ)
    (ht : t + 1 ≤ T) (c : HistoryPrefix InitComm Incr t) (z : Incr t)
    (γs : PrescHistory Priv U t) {γ : Prescription Priv U t} (hγ : γ ≠ d ⟨t, ht⟩ c γs) :
    coordObsPMF M I d (t + 1) ht ((c, z), (γs, γ)) = 0 := by
  rw [coordObsPMF_apply]
  exact (tsum_congr fun xp' ↦ coordRollout_succ_apply_of_ne M I d t ht xp' c z γs hγ).trans
    tsum_zero
lemma coordCommPMF_succ_apply (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t + 1 ≤ T)
    (c : HistoryPrefix InitComm Incr t) (z : Incr t) :
    coordCommPMF M I d (t + 1) ht (c, z) =
      let γs := reconstructPrescHistory d t (Nat.le_of_succ_le ht) c
      let γ := d ⟨t, ht⟩ c γs
      stepIncrPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs) γ z *
        coordCommPMF M I d t (Nat.le_of_succ_le ht) c := by
  rw [← coordObsPMF_apply_reconstructPrescHistory M I d (t + 1) ht (c, z),
    reconstructPrescHistory_succ, coordObsPMF_succ_apply_presc,
    coordObsPMF_apply_reconstructPrescHistory]

/-- Almost-sure Bayesian evolution of the coordinator's belief: along any observation tuple
$((c, z), (\gamma_s, \gamma))$ in the support of `coordObsPMF` at step $t + 1$, the prescription
$\gamma$ equals $d_t(c, \gamma_s)$, both $(c, \gamma_s)$ and $z$ have positive probability, and
$\Pi_{t+1} = \eta_t(\Pi_t, \gamma, z)$ via the strategy-independent map `beliefUpdate`. -/
theorem coordBelief_succ_eq_beliefUpdate (d : CoordStrategy Priv InitComm Incr U T) {t : ℕ}
    (ht : t + 1 ≤ T) {c : HistoryPrefix InitComm Incr t} {z : Incr t}
    {γs : PrescHistory Priv U t} {γ : Prescription Priv U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M I d (t + 1) ht).support) :
    γ = d ⟨t, ht⟩ c γs ∧
      (c, γs) ∈ (coordObsPMF M I d t (Nat.le_of_succ_le ht)).support ∧
      z ∈ (stepIncrPMF M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs) γ).support ∧
      coordBelief M I d (t + 1) ht (c, z) (γs, γ) =
        beliefUpdate M I t (coordBelief M I d t (Nat.le_of_succ_le ht) c γs) γ z := by
  have hobs_ne : coordObsPMF M I d (t + 1) ht ((c, z), (γs, γ)) ≠ 0 :=
    (PMF.mem_support_iff _ _).mp hsupp
  have hγ : γ = d ⟨t, ht⟩ c γs := by
    by_contra hne; exact hobs_ne (coordObsPMF_succ_apply_of_ne M I d t ht c z γs hne)
  subst hγ
  let π_t := coordBelief M I d t (Nat.le_of_succ_le ht) c γs
  let γ₀ := d ⟨t, ht⟩ c γs
  let obs_t := coordObsPMF M I d t (Nat.le_of_succ_le ht) (c, γs)
  have hprod : stepIncrPMF M I t π_t γ₀ z * obs_t ≠ 0 := by rwa [← coordObsPMF_succ_apply_presc]
  have hz_ne := left_ne_zero_of_mul hprod
  have hc_ne := right_ne_zero_of_mul hprod
  have hc_top : obs_t ≠ ∞ := (coordObsPMF M I d t (Nat.le_of_succ_le ht)).apply_ne_top (c, γs)
  refine ⟨rfl, (PMF.mem_support_iff _ _).mpr hc_ne, (PMF.mem_support_iff _ _).mpr hz_ne, ?_⟩
  ext xp'
  rw [coordBelief_apply_of_ne_zero M I d (t + 1) ht hobs_ne xp',
    beliefUpdate_apply_of_ne_zero M I t _ _ hz_ne xp',
    coordRollout_succ_apply_presc, coordObsPMF_succ_apply_presc]
  change stepNextPMF M I t π_t γ₀ (xp', z) * obs_t * (stepIncrPMF M I t π_t γ₀ z * obs_t)⁻¹ =
    stepNextPMF M I t π_t γ₀ (xp', z) * (stepIncrPMF M I t π_t γ₀ z)⁻¹
  rw [ENNReal.mul_inv (Or.inl hz_ne) (Or.inr hc_ne)]
  calc
    stepNextPMF M I t π_t γ₀ (xp', z) * obs_t * ((stepIncrPMF M I t π_t γ₀ z)⁻¹ * obs_t⁻¹) =
        stepNextPMF M I t π_t γ₀ (xp', z) * (stepIncrPMF M I t π_t γ₀ z)⁻¹ *
          (obs_t * obs_t⁻¹) := by ac_rfl
    _ = stepNextPMF M I t π_t γ₀ (xp', z) * (stepIncrPMF M I t π_t γ₀ z)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hc_ne hc_top, mul_one]

/-- Strategy-independent recursive belief tracker computing $\Pi_t$ from $(c_t, \gamma_{0:t-1})$
using only `initCoordBelief` and `beliefUpdate`. -/
noncomputable def trackedBelief :
    (t : ℕ) → HistoryPrefix InitComm Incr t → PrescHistory Priv U t → CoordBelief X₀ X Priv t
  | 0, c₀, _ => initCoordBelief M I c₀
  | t + 1, (c, z), (γs, γ) => beliefUpdate M I t (trackedBelief t c γs) γ z
@[simp, grind =]
lemma trackedBelief_zero (c₀ : HistoryPrefix InitComm Incr 0) (u : PrescHistory Priv U 0) :
    trackedBelief M I 0 c₀ u = initCoordBelief M I c₀ := rfl
@[simp, grind =]
lemma trackedBelief_succ (t : ℕ) (c : HistoryPrefix InitComm Incr t) (z : Incr t)
    (γs : PrescHistory Priv U t) (γ : Prescription Priv U t) :
    trackedBelief M I (t + 1) (c, z) (γs, γ) =
      beliefUpdate M I t (trackedBelief M I t c γs) γ z := rfl

/-- On every reachable coordinator observation $(c_t, \gamma_{0:t-1})$ under any strategy `d`,
`coordBelief` coincides with the strategy-independent recursive belief `trackedBelief`. -/
theorem coordBelief_eq_trackedBelief (d : CoordStrategy Priv InitComm Incr U T) {t : ℕ}
    (ht : t ≤ T) {c : HistoryPrefix InitComm Incr t} {γs : PrescHistory Priv U t}
    (hsupp : (c, γs) ∈ (coordObsPMF M I d t ht).support) :
    coordBelief M I d t ht c γs = trackedBelief M I t c γs := by
  induction t with
  | zero => exact coordBelief_zero M I d ht c γs
  | succ s ih =>
      rcases c with ⟨c', z⟩; rcases γs with ⟨γs', γ⟩
      obtain ⟨-, hc', -, hupd⟩ := coordBelief_succ_eq_beliefUpdate M I d ht hsupp
      rw [hupd, ih (Nat.le_of_succ_le ht) hc', trackedBelief_succ]
end BeliefUpdate

/-! ### Coordinator Dynamic Program, Prescription Compactness, and Continuity -/

/-- Prescription carrier $\mathcal{P}_t \to \Delta(\mathcal{U})$ valued in `Convexity.StdSimplex`,
endowing the prescription space $\mathcal{B}_t$ with its compact product topology. -/
abbrev SimplexPrescription (Priv : ℕ → Type*) (U : Type*) (t : ℕ) : Type _ :=
  Priv t → Convexity.StdSimplex ℝ U

/-- On a finite action space `U`, `SimplexPrescription Priv U t` is a compact topological space. -/
theorem compactSpace_simplexPrescription (Priv : ℕ → Type*) (U : Type*) [Finite U] (t : ℕ) :
    CompactSpace (SimplexPrescription Priv U t) := inferInstance

/-- Canonical equivalence between `SimplexPrescription Priv U t` and `Prescription Priv U t` on a
finite action space `U`. -/
noncomputable def simplexPrescEquiv {Priv : ℕ → Type*} {U : Type*} [Fintype U] {t : ℕ} :
    SimplexPrescription Priv U t ≃ Prescription Priv U t :=
  Equiv.piCongrRight fun _ ↦ stdSimplexEquivPMF U
@[simp, grind =]
lemma simplexPrescEquiv_apply {Priv : ℕ → Type*} {U : Type*} [Fintype U] {t : ℕ}
    (σ : SimplexPrescription Priv U t) (p : Priv t) (u : U) :
    simplexPrescEquiv σ p u = ENNReal.ofReal ((σ p).weights u) := rfl
@[grind =]
lemma toReal_simplexPrescEquiv_apply {Priv : ℕ → Type*} {U : Type*} [Fintype U] {t : ℕ}
    (σ : SimplexPrescription Priv U t) (p : Priv t) (u : U) :
    (simplexPrescEquiv σ p u).toReal = (σ p).weights u := by
  rw [simplexPrescEquiv_apply, ENNReal.toReal_ofReal ((σ p).weights_nonneg u)]
@[simp, grind =]
lemma weights_simplexPrescEquiv_symm_apply {Priv : ℕ → Type*} {U : Type*} [Fintype U] {t : ℕ}
    (γ : Prescription Priv U t) (p : Priv t) (u : U) :
    ((simplexPrescEquiv.symm γ) p).weights u = (γ p u).toReal := rfl
section DynamicProgramDefs

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  [Fintype X₀] [Fintype X] [Fintype U]

/-- Immediate one-step expected cost $\mathbb{E}[k_t(X_t, U_t) \mid \Pi_t = \pi_t,
\Gamma_t = \gamma_t]$ on finite state and action spaces. -/
noncomputable def stepExpectedCost (M : DecentralizedTeam X₀ X U W₀ W) (t : ℕ)
    (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) : ℝ :=
  ∑ xu : (X₀ × X × X) × (U × U), (stepStateActionPMF π γ xu).toReal * M.stageCost t xu.1 xu.2
lemma stepExpectedCost_def (M : DecentralizedTeam X₀ X U W₀ W) (t : ℕ)
    (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepExpectedCost M t π γ = ∑ xu : (X₀ × X × X) × (U × U),
      (stepStateActionPMF π γ xu).toReal * M.stageCost t xu.1 xu.2 := rfl
lemma stepExpectedCost_eq_sum_beliefState {t : ℕ} [Fintype (Priv t)]
    (M : DecentralizedTeam X₀ X U W₀ W) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    stepExpectedCost M t π γ = ∑ xp : BeliefState X₀ X Priv t, (π xp).toReal *
      ∑ u₁ : U, (γ xp.2.1 u₁).toReal * ∑ u₂ : U, (γ xp.2.2 u₂).toReal *
        M.stageCost t xp.1 (u₁, u₂) := by
  have h1 : ∀ xu : (X₀ × X × X) × (U × U), (stepStateActionPMF π γ xu).toReal =
      ∑ p : Priv t × Priv t,
        (π (xu.1, p)).toReal * (γ p.1 xu.2.1).toReal * (γ p.2 xu.2.2).toReal := fun xu ↦ by
    rw [stepStateActionPMF_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    · exact fun p _ ↦ ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (π.apply_ne_top _) ((γ p.1).apply_ne_top _)) ((γ p.2).apply_ne_top _)
  simp_rw [stepExpectedCost_def, h1, Finset.sum_mul]
  rw [Fintype.sum_prod_type (f := fun xu : (X₀ × X × X) × (U × U) ↦ _),
    Fintype.sum_prod_type (f := fun xp : (X₀ × X × X) × (Priv t × Priv t) ↦ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [∀ s, Fintype (Incr s)]
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Auxiliary backward dynamic-programming value function indexed by remaining horizon `rem`. -/
noncomputable def dpValueAux : (rem t : ℕ) → CoordBelief X₀ X Priv t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, π =>
      sInf (Set.range fun γ : Prescription Priv U t ↦
        stepExpectedCost M t π γ + ∑ z : Incr t,
          (stepIncrPMF M I t π γ z).toReal * dpValueAux rem (t + 1) (beliefUpdate M I t π γ z))
@[simp, grind =]
lemma dpValueAux_zero (t : ℕ) (π : CoordBelief X₀ X Priv t) : dpValueAux M I 0 t π = 0 := rfl
lemma dpValueAux_succ (rem t : ℕ) (π : CoordBelief X₀ X Priv t) :
    dpValueAux M I (rem + 1) t π = sInf (Set.range fun γ : Prescription Priv U t ↦
      stepExpectedCost M t π γ + ∑ z : Incr t,
        (stepIncrPMF M I t π γ z).toReal * dpValueAux M I rem (t + 1) (beliefUpdate M I t π γ z)) :=
  rfl

/-- Coordinator dynamic-programming value function $V_t(\pi_t)$ over horizon $T$ at step $t$. -/
noncomputable def dpValue (T t : ℕ) (π : CoordBelief X₀ X Priv t) : ℝ := dpValueAux M I (T - t) t π
lemma dpValue_def (T t : ℕ) (π : CoordBelief X₀ X Priv t) :
    dpValue M I T t π = dpValueAux M I (T - t) t π := rfl

/-- Coordinator Bellman action-value function $Q_t(\pi_t, \gamma_t) = \mathbb{E}[k_t(X_t, U_t) +
V_{t+1}(\eta_t(\pi_t, \gamma_t, Z_{t+1})) \mid \Pi_t = \pi_t, \Gamma_t = \gamma_t]$. -/
noncomputable def dpQ (T t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) : ℝ :=
  stepExpectedCost M t π γ + ∑ z : Incr t,
    (stepIncrPMF M I t π γ z).toReal * dpValue M I T (t + 1) (beliefUpdate M I t π γ z)
lemma dpQ_def (T t : ℕ) (π : CoordBelief X₀ X Priv t) (γ : Prescription Priv U t) :
    dpQ M I T t π γ = stepExpectedCost M t π γ + ∑ z : Incr t,
      (stepIncrPMF M I t π γ z).toReal * dpValue M I T (t + 1) (beliefUpdate M I t π γ z) := rfl

/-- Terminal boundary condition $V_T(\pi_T) = 0$. -/
@[simp, grind =]
theorem dpValue_self (T : ℕ) (π : CoordBelief X₀ X Priv T) : dpValue M I T T π = 0 := by
  simp [dpValue_def]
lemma dpValue_of_le {T t : ℕ} (h : T ≤ t) (π : CoordBelief X₀ X Priv t) :
    dpValue M I T t π = 0 := by rw [dpValue_def, Nat.sub_eq_zero_of_le h, dpValueAux_zero]

/-- Bellman dynamic-programming recursion $V_t(\pi_t) = \inf_{\gamma_t \in \mathcal{B}_t}
Q_t(\pi_t, \gamma_t)$ for $t < T$. -/
theorem dpValue_eq_sInf {T t : ℕ} (ht : t < T) (π : CoordBelief X₀ X Priv t) :
    dpValue M I T t π = sInf (Set.range (dpQ M I T t π)) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [dpValue_def, hsub, dpValueAux_succ]; rfl
end DynamicProgramDefs
lemma isProbDist_normWeights {S : Type*} [Fintype S] (μ : S → ℝ) (hpos : 0 < ∑ s : S, max (μ s) 0) :
    ProbabilityTheory.IsProbDist (fun s ↦ max (μ s) 0 / ∑ s' : S, max (μ s') 0) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun s ↦ div_nonneg (le_max_right _ _) hpos.le, by rw [← Finset.sum_div, div_self hpos.ne']⟩
private lemma toReal_pmf_bind_fintype {α β : Type*} [Fintype α] (μ : PMF α) (f : α → PMF β)
    (b : β) : ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · exact fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)
section UnnormalizedHomogeneity

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  [Fintype X₀] [Fintype X] [Fintype U] [∀ s, Fintype (Priv s)] [∀ s, Fintype (Incr s)]
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Positively $1$-homogeneous extension of `dpValueAux` to unnormalized real weight vectors
$\mu : \mathrm{BeliefState} \to \mathbb{R}$ via clamping to the nonnegative orthant. -/
noncomputable def unnormValue (rem t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ) : ℝ :=
  if hpos : 0 < ∑ s : BeliefState X₀ X Priv t, max (μ s) 0 then
    (∑ s : BeliefState X₀ X Priv t, max (μ s) 0) *
      dpValueAux M I rem t (isProbDist_normWeights μ hpos).toPMF
  else 0
lemma unnormValue_def (rem t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ) :
    unnormValue M I rem t μ = if hpos : 0 < ∑ s : BeliefState X₀ X Priv t, max (μ s) 0 then
      (∑ s : BeliefState X₀ X Priv t, max (μ s) 0) *
        dpValueAux M I rem t (isProbDist_normWeights μ hpos).toPMF
    else 0 := rfl
omit [∀ s, Fintype (Incr s)] in
/-- Unnormalized Bayesian numerator vector for $(X_{t+1}, P_{t+1})$ at increment $z \in
\mathrm{Incr}\,t$, polynomial in $(\max(\mu, 0), \sigma)$ with zero division. -/
noncomputable def unnormBayesNumerator (t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ)
    (σ : SimplexPrescription Priv U t) (z : Incr t) (xp' : BeliefState X₀ X Priv (t + 1)) : ℝ :=
  ∑ xp : BeliefState X₀ X Priv t, max (μ xp) 0 * ∑ u₁ : U, (σ xp.2.1).weights u₁ *
    ∑ u₂ : U, (σ xp.2.2).weights u₂ *
      (M.distPMF.map (stepTransitionTuple M I t xp.1 xp.2 (u₁, u₂)) (xp', z)).toReal
omit [∀ s, Fintype (Incr s)] in
lemma unnormBayesNumerator_def (t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ)
    (σ : SimplexPrescription Priv U t) (z : Incr t) (xp' : BeliefState X₀ X Priv (t + 1)) :
    unnormBayesNumerator M I t μ σ z xp' = ∑ xp : BeliefState X₀ X Priv t, max (μ xp) 0 *
      ∑ u₁ : U, (σ xp.2.1).weights u₁ * ∑ u₂ : U, (σ xp.2.2).weights u₂ *
        (M.distPMF.map (stepTransitionTuple M I t xp.1 xp.2 (u₁, u₂)) (xp', z)).toReal := rfl
lemma unnormValue_zero_rem (t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ) :
    unnormValue M I 0 t μ = 0 := by rw [unnormValue_def]; split_ifs <;> simp
lemma unnormValue_of_sum_eq_zero (rem t : ℕ) {μ : BeliefState X₀ X Priv t → ℝ}
    (h0 : ∑ s : BeliefState X₀ X Priv t, max (μ s) 0 = 0) : unnormValue M I rem t μ = 0 := by
  rw [unnormValue_def]
  split_ifs with hpos
  · linarith
  · rfl

/-- Positive homogeneity of `unnormValue` on nonnegative multiples of any `CoordBelief`. -/
theorem unnormValue_smul_toProbDist (rem t : ℕ) (π : CoordBelief X₀ X Priv t) {c : ℝ}
    (hc : 0 ≤ c) :
    unnormValue M I rem t (fun s ↦ c * (π s).toReal) = c * dpValueAux M I rem t π := by
  have hmax : ∀ s : BeliefState X₀ X Priv t, max (c * (π s).toReal) 0 = c * (π s).toReal :=
    fun s ↦ max_eq_left (mul_nonneg hc ENNReal.toReal_nonneg)
  have hsum : ∑ s : BeliefState X₀ X Priv t, max (c * (π s).toReal) 0 = c := by
    simp_rw [hmax, ← Finset.mul_sum, π.sum_toReal_eq_one, mul_one]
  rw [unnormValue_def]; split_ifs with hpos
  · have hc_pos : 0 < c := by rwa [← hsum]
    have hpmf : (isProbDist_normWeights (fun s ↦ c * (π s).toReal) hpos).toPMF = π := by
      ext s
      rw [ProbabilityTheory.IsProbDist.toPMF_apply, hmax s, hsum,
        mul_div_cancel_left₀ _ hc_pos.ne', ENNReal.ofReal_toReal (π.apply_ne_top s)]
    rw [hpmf, hsum]
  · simp [le_antisymm (by linarith) hc]

/-- Evaluating `unnormValue` at the probability weight vector of a `CoordBelief` recovers
`dpValueAux`. -/
theorem unnormValue_toProbDist (rem t : ℕ) (π : CoordBelief X₀ X Priv t) :
    unnormValue M I rem t (fun s ↦ (π s).toReal) = dpValueAux M I rem t π := by
  simpa using unnormValue_smul_toProbDist M I rem t π zero_le_one
omit [∀ s, Fintype (Incr s)] in
private lemma unnormBayesNumerator_smul_toProbDist (t : ℕ) (π : CoordBelief X₀ X Priv t) {c : ℝ}
    (hc : 0 ≤ c) (σ : SimplexPrescription Priv U t) (z : Incr t)
    (xp' : BeliefState X₀ X Priv (t + 1)) :
    unnormBayesNumerator M I t (fun s ↦ c * (π s).toReal) σ z xp' =
      (c * (stepIncrPMF M I t π (simplexPrescEquiv σ) z).toReal) *
        (beliefUpdate M I t π (simplexPrescEquiv σ) z xp').toReal := by
  have hnext : (stepNextPMF M I t π (simplexPrescEquiv σ) (xp', z)).toReal =
      ∑ xp : BeliefState X₀ X Priv t, (π xp).toReal * ∑ u₁ : U, (σ xp.2.1).weights u₁ *
        ∑ u₂ : U, (σ xp.2.2).weights u₂ *
          (M.distPMF.map (stepTransitionTuple M I t xp.1 xp.2 (u₁, u₂)) (xp', z)).toReal := by
    rw [stepNextPMF_def, toReal_pmf_bind_fintype]
    refine Finset.sum_congr rfl fun ⟨x, p⟩ _ ↦ ?_
    rw [toReal_pmf_bind_fintype]; congr 1
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [toReal_simplexPrescEquiv_apply, toReal_pmf_bind_fintype]; congr 1
    exact Finset.sum_congr rfl fun u₂ _ ↦ by rw [toReal_simplexPrescEquiv_apply]
  calc
    unnormBayesNumerator M I t (fun s ↦ c * (π s).toReal) σ z xp' =
        c * (stepNextPMF M I t π (simplexPrescEquiv σ) (xp', z)).toReal := by
      rw [unnormBayesNumerator_def, hnext, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xp _ ↦ by
        rw [max_eq_left (mul_nonneg hc ENNReal.toReal_nonneg), mul_assoc]
    _ = (c * (stepIncrPMF M I t π (simplexPrescEquiv σ) z).toReal) *
          (beliefUpdate M I t π (simplexPrescEquiv σ) z xp').toReal := by
      rw [← beliefUpdate_mul_stepIncrPMF, ENNReal.toReal_mul]; ring

/-- Division-free representation of the future expected `dpValueAux` term via `unnormValue` and
`unnormBayesNumerator`. -/
theorem unnormValue_unnormBayesNumerator_smul (rem t : ℕ) (π : CoordBelief X₀ X Priv t) {c : ℝ}
    (hc : 0 ≤ c) (σ : SimplexPrescription Priv U t) (z : Incr t) :
    unnormValue M I rem (t + 1) (unnormBayesNumerator M I t (fun s ↦ c * (π s).toReal) σ z) =
      c * ((stepIncrPMF M I t π (simplexPrescEquiv σ) z).toReal *
        dpValueAux M I rem (t + 1) (beliefUpdate M I t π (simplexPrescEquiv σ) z)) := by
  rw [funext (unnormBayesNumerator_smul_toProbDist M I t π hc σ z),
    unnormValue_smul_toProbDist M I rem (t + 1) _ (mul_nonneg hc ENNReal.toReal_nonneg), mul_assoc]
private noncomputable def dpQAux (rem t : ℕ) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) : ℝ :=
  stepExpectedCost M t π γ + ∑ z : Incr t,
    (stepIncrPMF M I t π γ z).toReal * dpValueAux M I rem (t + 1) (beliefUpdate M I t π γ z)
private noncomputable def unnormQ (rem t : ℕ) (μ : BeliefState X₀ X Priv t → ℝ)
    (σ : SimplexPrescription Priv U t) : ℝ :=
  (∑ xp : BeliefState X₀ X Priv t, max (μ xp) 0 * ∑ u₁ : U, (σ xp.2.1).weights u₁ *
    ∑ u₂ : U, (σ xp.2.2).weights u₂ * M.stageCost t xp.1 (u₁, u₂)) +
    ∑ z : Incr t, unnormValue M I rem (t + 1) (unnormBayesNumerator M I t μ σ z)
private lemma unnormQ_congr_max (rem t : ℕ) {μ₁ μ₂ : BeliefState X₀ X Priv t → ℝ}
    (hmax : ∀ s, max (μ₁ s) 0 = max (μ₂ s) 0) (σ : SimplexPrescription Priv U t) :
    unnormQ M I rem t μ₁ σ = unnormQ M I rem t μ₂ σ := by
  have hnum : ∀ z, unnormBayesNumerator M I t μ₁ σ z = unnormBayesNumerator M I t μ₂ σ z :=
    fun z ↦ funext fun xp' ↦ Finset.sum_congr rfl fun xp _ ↦ by rw [hmax xp]
  unfold unnormQ; simp_rw [hmax, hnum]
private lemma unnormQ_smul_toProbDist (rem t : ℕ) (π : CoordBelief X₀ X Priv t) {c : ℝ}
    (hc : 0 ≤ c) (σ : SimplexPrescription Priv U t) :
    unnormQ M I rem t (fun s ↦ c * (π s).toReal) σ =
      c * dpQAux M I rem t π (simplexPrescEquiv σ) := by
  unfold unnormQ dpQAux
  rw [stepExpectedCost_eq_sum_beliefState, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun xp _ ↦ ?_
    rw [max_eq_left (mul_nonneg hc ENNReal.toReal_nonneg), mul_assoc]; congr 1; congr 1
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [toReal_simplexPrescEquiv_apply]; congr 1
    exact Finset.sum_congr rfl fun u₂ _ ↦ by rw [toReal_simplexPrescEquiv_apply]
  · exact Finset.sum_congr rfl fun z _ ↦ unnormValue_unnormBayesNumerator_smul M I rem t π hc σ z
private lemma continuous_uncurry_unnormQ (rem t : ℕ)
    (hcont : Continuous (unnormValue M I rem (t + 1))) :
    Continuous (Function.uncurry (unnormQ M I rem t)) := by
  have hw : ∀ (p : Priv t) (u : U),
      Continuous (fun q : (BeliefState X₀ X Priv t → ℝ) × SimplexPrescription Priv U t ↦
        (q.2 p).weights u) := fun p u ↦
    (Convexity.StdSimplex.continuous_weights_apply ℝ u).comp
      ((continuous_apply p).comp continuous_snd)
  have hμ : ∀ xp : BeliefState X₀ X Priv t,
      Continuous (fun q : (BeliefState X₀ X Priv t → ℝ) × SimplexPrescription Priv U t ↦
        max (q.1 xp) 0) := fun xp ↦ ((continuous_apply xp).comp continuous_fst).max continuous_const
  have hnum : ∀ z : Incr t,
      Continuous (fun q : (BeliefState X₀ X Priv t → ℝ) × SimplexPrescription Priv U t ↦
        unnormBayesNumerator M I t q.1 q.2 z) := fun z ↦ continuous_pi fun xp' ↦ by
    simp only [unnormBayesNumerator_def]
    refine continuous_finsetSum (M := ℝ) _ fun xp _ ↦ (hμ xp).mul ?_
    refine continuous_finsetSum (M := ℝ) _ fun u₁ _ ↦ (hw xp.2.1 u₁).mul ?_
    exact continuous_finsetSum (M := ℝ) _ fun u₂ _ ↦ (hw xp.2.2 u₂).mul continuous_const
  change Continuous (fun q : (BeliefState X₀ X Priv t → ℝ) × SimplexPrescription Priv U t ↦
    unnormQ M I rem t q.1 q.2)
  unfold unnormQ
  refine Continuous.add ?_ (continuous_finsetSum (M := ℝ) _ fun z _ ↦ hcont.comp (hnum z))
  refine continuous_finsetSum (M := ℝ) _ fun xp _ ↦ (hμ xp).mul ?_
  refine continuous_finsetSum (M := ℝ) _ fun u₁ _ ↦ (hw xp.2.1 u₁).mul ?_
  exact continuous_finsetSum (M := ℝ) _ fun u₂ _ ↦ (hw xp.2.2 u₂).mul continuous_const

/-- Continuity of the unnormalized value function `unnormValue M I rem t` on
`BeliefState X₀ X Priv t → ℝ` for every remaining horizon `rem` and stage `t`. -/
theorem continuous_unnormValue [Nonempty U] (rem t : ℕ) : Continuous (unnormValue M I rem t) := by
  induction rem generalizing t with
  | zero =>
      rw [funext (unnormValue_zero_rem M I t)]; exact continuous_const
  | succ k ih =>
      obtain ⟨u₀⟩ := ‹Nonempty U›
      have hne : (Set.univ : Set (SimplexPrescription Priv U t)).Nonempty :=
        ⟨fun _ ↦ Convexity.StdSimplex.single u₀, Set.mem_univ _⟩
      have hq := continuous_uncurry_unnormQ M I k t (ih (t + 1))
      have heq : unnormValue M I (k + 1) t = fun μ ↦ sInf (unnormQ M I k t μ '' Set.univ) := by
        ext μ; rw [unnormValue_def]; split_ifs with hpos
        · set c := ∑ s : BeliefState X₀ X Priv t, max (μ s) 0
          set π := (isProbDist_normWeights μ hpos).toPMF
          have hslice : Continuous (fun σ : SimplexPrescription Priv U t ↦
              dpQAux M I k t π (simplexPrescEquiv σ)) := by
            have h1 : (fun σ ↦ dpQAux M I k t π (simplexPrescEquiv σ)) =
                unnormQ M I k t (fun s ↦ (π s).toReal) := by
              ext σ; simpa using (unnormQ_smul_toProbDist M I k t π zero_le_one σ).symm
            rw [h1]; exact hq.comp (.prodMk_right _)
          obtain ⟨σ₀, -, hσ₀_eq, hσ₀_le⟩ :=
            isCompact_univ.exists_sInf_image_eq_and_le hne hslice.continuousOn
          have hval : dpValueAux M I (k + 1) t π = dpQAux M I k t π (simplexPrescEquiv σ₀) := by
            change sInf (Set.range (dpQAux M I k t π)) = _
            rwa [← simplexPrescEquiv.surjective.range_comp (dpQAux M I k t π), ← Set.image_univ]
          have hμ_eq : ∀ σ, unnormQ M I k t μ σ = c * dpQAux M I k t π (simplexPrescEquiv σ) := by
            intro σ; rw [← unnormQ_smul_toProbDist M I k t π hpos.le σ]
            refine unnormQ_congr_max M I k t (fun s ↦ ?_) σ
            rw [(isProbDist_normWeights μ hpos).toReal_toPMF_apply s, mul_div_cancel₀ _ hpos.ne',
              max_eq_left (le_max_right _ _)]
          have hleast : IsLeast (unnormQ M I k t μ '' Set.univ)
              (c * dpQAux M I k t π (simplexPrescEquiv σ₀)) := by
            refine ⟨⟨σ₀, Set.mem_univ _, hμ_eq σ₀⟩, ?_⟩
            rintro _ ⟨σ, -, rfl⟩; rw [hμ_eq σ]
            exact mul_le_mul_of_nonneg_left (hσ₀_le σ (Set.mem_univ σ)) hpos.le
          rw [hval, hleast.csInf_eq]
        · have hmax0 : ∀ s : BeliefState X₀ X Priv t, max (μ s) 0 = 0 := fun s ↦
            le_antisymm ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
              (Finset.mem_univ s)).trans (not_lt.mp hpos)) (le_max_right _ _)
          have hq0 : ∀ σ, unnormQ M I k t μ σ = 0 := fun σ ↦ by
            unfold unnormQ; simp_rw [hmax0, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_eq_zero fun z _ ↦ unnormValue_of_sum_eq_zero M I k (t + 1) ?_
            simp_rw [unnormBayesNumerator_def, hmax0, zero_mul, Finset.sum_const_zero, max_self]
            exact Finset.sum_const_zero
          have hleast : IsLeast (unnormQ M I k t μ '' Set.univ) 0 := by
            refine ⟨⟨fun _ ↦ Convexity.StdSimplex.single u₀, Set.mem_univ _, hq0 _⟩, ?_⟩
            rintro _ ⟨σ, -, rfl⟩; rw [hq0 σ]
          exact hleast.csInf_eq.symm
      rw [heq]; exact isCompact_univ.continuous_sInf hq
end UnnormalizedHomogeneity
section Attainment

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  [Fintype X₀] [Fintype X] [Fintype U] [∀ s, Finite (Priv s)] [∀ s, Fintype (Incr s)]
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- For every belief $\pi_t$, the Bellman objective $Q_t(\pi_t, \cdot)$ is continuous on the
compact prescription space `SimplexPrescription Priv U t`. -/
theorem continuous_dpQ_simplex [Nonempty U] (T t : ℕ) (π : CoordBelief X₀ X Priv t) :
    Continuous (fun σ : SimplexPrescription Priv U t ↦ dpQ M I T t π (simplexPrescEquiv σ)) := by
  classical
  have hPriv : ∀ s, Fintype (Priv s) := fun s ↦ Fintype.ofFinite (Priv s)
  have hcont := continuous_uncurry_unnormQ M I (T - (t + 1)) t
    (continuous_unnormValue M I (T - (t + 1)) (t + 1))
  have heq : (fun σ : SimplexPrescription Priv U t ↦ dpQ M I T t π (simplexPrescEquiv σ)) =
      unnormQ M I (T - (t + 1)) t (fun s ↦ (π s).toReal) := by
    ext σ; simpa [dpQ_def, dpValue_def, dpQAux] using
      (unnormQ_smul_toProbDist M I (T - (t + 1)) t π zero_le_one σ).symm
  rw [heq]; exact hcont.comp (.prodMk_right _)

/-- At every stage $t < T$ and belief $\pi_t$, the infimum in `dpValue M I T t π` is attained by a
minimizing prescription $\gamma_t \in \mathcal{B}_t$. -/
theorem exists_isLeast_dpQ [Nonempty U] {T t : ℕ} (_ht : t < T) (π : CoordBelief X₀ X Priv t) :
    ∃ γ : Prescription Priv U t, IsLeast (Set.range (dpQ M I T t π)) (dpQ M I T t π γ) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨σ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ ↦ Convexity.StdSimplex.single u₀, Set.mem_univ _⟩
    (continuous_dpQ_simplex M I T t π).continuousOn
  refine ⟨simplexPrescEquiv σ₀, ⟨simplexPrescEquiv σ₀, rfl⟩, ?_⟩
  rintro _ ⟨γ', rfl⟩; simpa using hmin (Set.mem_univ (simplexPrescEquiv.symm γ'))

/-- Existence of a prescription attaining `dpValue M I T t π` for $t < T$. -/
theorem exists_dpQ_eq_dpValue [Nonempty U] {T t : ℕ} (ht : t < T) (π : CoordBelief X₀ X Priv t) :
    ∃ γ : Prescription Priv U t, dpQ M I T t π γ = dpValue M I T t π ∧
      ∀ γ' : Prescription Priv U t, dpValue M I T t π ≤ dpQ M I T t π γ' := by
  obtain ⟨γ, hleast⟩ := exists_isLeast_dpQ M I ht π
  have hval : dpQ M I T t π γ = dpValue M I T t π := by
    rw [dpValue_eq_sInf M I ht π, hleast.csInf_eq]
  exact ⟨γ, hval, fun γ' ↦ hval ▸ hleast.2 ⟨γ', rfl⟩⟩

/-- Lower-bound inequality $V_t(\pi_t) \le Q_t(\pi_t, \gamma_t)$ for $t < T$. -/
theorem dpValue_le_dpQ [Nonempty U] {T t : ℕ} (ht : t < T) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) : dpValue M I T t π ≤ dpQ M I T t π γ :=
  let ⟨_, _, hle⟩ := exists_dpQ_eq_dpValue M I ht π; hle γ

/-- A prescription $\gamma_t$ attains $V_t(\pi_t)$ iff it minimizes $Q_t(\pi_t, \cdot)$. -/
theorem dpQ_eq_dpValue_iff [Nonempty U] {T t : ℕ} (ht : t < T) (π : CoordBelief X₀ X Priv t)
    (γ : Prescription Priv U t) :
    dpQ M I T t π γ = dpValue M I T t π ↔
      ∀ γ' : Prescription Priv U t, dpQ M I T t π γ ≤ dpQ M I T t π γ' := by
  refine ⟨fun heq γ' ↦ heq ▸ dpValue_le_dpQ M I ht π γ', fun hmin ↦ ?_⟩
  obtain ⟨γ₀, hγ₀_eq, _⟩ := exists_dpQ_eq_dpValue M I ht π
  exact le_antisymm (hγ₀_eq ▸ hmin γ₀) (dpValue_le_dpQ M I ht π γ)
end Attainment

/-! ### Dynamic Programming Optimality Verification and Optimal Strategy Synthesis -/
section VerificationAndSynthesis

variable {X₀ X U W₀ W : Type*} {Priv : ℕ → Type*} {InitComm : Type u} {Incr : ℕ → Type u}
  [Fintype X₀] [Fintype X] [Fintype U]
  (M : DecentralizedTeam X₀ X U W₀ W) (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr)

/-- Tail coordinator expected cost from stage `t` through `T - 1`. -/
noncomputable def coordExpectedCostFrom {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t ≤ s.val),
    ∑ xu : (X₀ × X × X) × (U × U),
      (coordStageStateActionPMF M I d s xu).toReal * M.stageCost s.val xu.1 xu.2
private lemma coordExpectedCostFrom_zero {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    coordExpectedCostFrom M I d 0 = coordExpectedCost M I d := by
  simp [coordExpectedCostFrom, coordExpectedCost_def]
private lemma coordExpectedCostFrom_self {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    coordExpectedCostFrom M I d T = 0 := by
  have hempty : Finset.univ.filter (fun s : Fin T ↦ T ≤ s.val) = ∅ := by
    ext s; simp [not_le.mpr s.isLt]
  simp [coordExpectedCostFrom, hempty]
private lemma coordExpectedCostFrom_eq_add_succ {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    {t : ℕ} (ht : t < T) :
    coordExpectedCostFrom M I d t =
      (∑ xu : (X₀ × X × X) × (U × U),
        (coordStageStateActionPMF M I d ⟨t, ht⟩ xu).toReal * M.stageCost t xu.1 xu.2) +
        coordExpectedCostFrom M I d (t + 1) := by
  classical
  have hfilter : Finset.univ.filter (fun s : Fin T ↦ t ≤ s.val) =
      insert (⟨t, ht⟩ : Fin T) (Finset.univ.filter (fun s : Fin T ↦ t + 1 ≤ s.val)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  unfold coordExpectedCostFrom
  rw [hfilter, Finset.sum_insert (by simp)]

/-- Initial expected dynamic-programming value $\mathbb{E}[V_1(\Pi_1)]$ averaged over $C_1$. -/
noncomputable def initExpectedDPValue [Fintype InitComm] [∀ s, Fintype (Incr s)] (T : ℕ) : ℝ :=
  ∑ c₀ : InitComm, (initCommPMF M I c₀).toReal * dpValue M I T 0 (initCoordBelief M I c₀)
lemma initExpectedDPValue_def [Fintype InitComm] [∀ s, Fintype (Incr s)] (T : ℕ) :
    initExpectedDPValue M I T =
      ∑ c₀ : InitComm, (initCommPMF M I c₀).toReal * dpValue M I T 0 (initCoordBelief M I c₀) := rfl
lemma initExpectedDPValue_eq_sum_coordObsPMF [Fintype InitComm] [∀ s, Fintype (Incr s)]
    {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    initExpectedDPValue M I T = ∑ c₀ : InitComm,
      (coordObsPMF M I d 0 (Nat.zero_le T) (c₀, PUnit.unit)).toReal *
        dpValue M I T 0 (coordBelief M I d 0 (Nat.zero_le T) c₀ PUnit.unit) := by
  rw [initExpectedDPValue_def]; refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  rw [coordObsPMF_zero_apply M I d (Nat.zero_le T) c₀ PUnit.unit,
    coordBelief_zero M I d (Nat.zero_le T) c₀ PUnit.unit]
private noncomputable def expectedDPAt [Fintype InitComm] [∀ s, Fintype (Incr s)]
    {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) (t : ℕ) (ht : t ≤ T) : ℝ :=
  ∑ c : HistoryPrefix InitComm Incr t,
    (coordCommPMF M I d t ht c).toReal *
      dpValue M I T t (coordBelief M I d t ht c (reconstructPrescHistory d t ht c))
private lemma stageCost_add_nextExpectedDP_eq_sum_dpQ [Fintype InitComm] [∀ s, Fintype (Incr s)]
    {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) {t : ℕ} (ht : t < T) :
    (∑ xu : (X₀ × X × X) × (U × U),
        (coordStageStateActionPMF M I d ⟨t, ht⟩ xu).toReal * M.stageCost t xu.1 xu.2) +
      expectedDPAt M I d (t + 1) (Nat.succ_le_of_lt ht) =
      ∑ c : HistoryPrefix InitComm Incr t,
        let γs := reconstructPrescHistory d t (Nat.le_of_lt ht) c
        (coordCommPMF M I d t (Nat.le_of_lt ht) c).toReal *
          dpQ M I T t (coordBelief M I d t (Nat.le_of_lt ht) c γs) (d ⟨t, ht⟩ c γs) := by
  have hstage : (∑ xu : (X₀ × X × X) × (U × U),
      (coordStageStateActionPMF M I d ⟨t, ht⟩ xu).toReal * M.stageCost t xu.1 xu.2) =
      ∑ c : HistoryPrefix InitComm Incr t,
        let γs := reconstructPrescHistory d t (Nat.le_of_lt ht) c
        (coordCommPMF M I d t (Nat.le_of_lt ht) c).toReal *
          stepExpectedCost M t (coordBelief M I d t (Nat.le_of_lt ht) c γs) (d ⟨t, ht⟩ c γs) := by
    simp_rw [coordStageStateActionPMF_eq_coordCommPMF_bind, toReal_pmf_bind_fintype, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [stepExpectedCost_def, Finset.mul_sum, mul_assoc]
  have hnext : expectedDPAt M I d (t + 1) (Nat.succ_le_of_lt ht) =
      ∑ c : HistoryPrefix InitComm Incr t,
        let γs := reconstructPrescHistory d t (Nat.le_of_lt ht) c
        let γ := d ⟨t, ht⟩ c γs
        (coordCommPMF M I d t (Nat.le_of_lt ht) c).toReal * ∑ z : Incr t,
          (stepIncrPMF M I t (coordBelief M I d t (Nat.le_of_lt ht) c γs) γ z).toReal *
            dpValue M I T (t + 1)
              (beliefUpdate M I t (coordBelief M I d t (Nat.le_of_lt ht) c γs) γ z) := by
    unfold expectedDPAt; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    let ht1 : t + 1 ≤ T := Nat.succ_le_of_lt ht
    let ht' : t ≤ T := Nat.le_of_lt ht
    let γs := reconstructPrescHistory d t ht' c
    let γ := d ⟨t, ht⟩ c γs
    by_cases hcz : coordCommPMF M I d (t + 1) ht1 (c, z) = 0
    · have hprod0 := (coordCommPMF_succ_apply M I d t ht1 c z).symm.trans hcz
      have hreal0 : (coordCommPMF M I d t ht' c).toReal *
          (stepIncrPMF M I t (coordBelief M I d t ht' c γs) γ z).toReal = 0 := by
        rw [mul_comm, ← ENNReal.toReal_mul, hprod0, ENNReal.toReal_zero]
      rw [hcz, ENNReal.toReal_zero, zero_mul, ← mul_assoc, hreal0, zero_mul]
    · have hsupp := (mem_support_coordCommPMF_iff_coordObsPMF M I d (t + 1) ht1 (c, z)).mp
        ((PMF.mem_support_iff _ _).mpr hcz)
      have hupd : coordBelief M I d (t + 1) ht1 (c, z) (γs, γ) =
          beliefUpdate M I t (coordBelief M I d t ht' c γs) γ z :=
        (coordBelief_succ_eq_beliefUpdate M I d ht1 hsupp).2.2.2
      rw [reconstructPrescHistory_succ]
      change (coordCommPMF M I d (t + 1) ht1 (c, z)).toReal *
          dpValue M I T (t + 1) (coordBelief M I d (t + 1) ht1 (c, z) (γs, γ)) = _
      rw [hupd, coordCommPMF_succ_apply, ENNReal.toReal_mul]; ring
  rw [hstage, hnext, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← mul_add, ← dpQ_def]
private lemma expectedDPAt_le_coordExpectedCostFrom [Nonempty U] [∀ s, Finite (Priv s)]
    [Fintype InitComm] [∀ s, Fintype (Incr s)]
    {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) (rem t : ℕ) (hrem : t + rem = T) :
    expectedDPAt M I d t (by omega) ≤ coordExpectedCostFrom M I d t := by
  induction rem generalizing t with
  | zero =>
      obtain rfl : t = T := by omega
      simp [expectedDPAt, coordExpectedCostFrom_self]
  | succ k ih =>
      have ht : t < T := by omega
      have h1 : expectedDPAt M I d t (Nat.le_of_lt ht) ≤
          ∑ c : HistoryPrefix InitComm Incr t,
            let γs := reconstructPrescHistory d t (Nat.le_of_lt ht) c
            (coordCommPMF M I d t (Nat.le_of_lt ht) c).toReal *
              dpQ M I T t (coordBelief M I d t (Nat.le_of_lt ht) c γs) (d ⟨t, ht⟩ c γs) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (dpValue_le_dpQ M I ht _ _) ENNReal.toReal_nonneg
      rw [← stageCost_add_nextExpectedDP_eq_sum_dpQ M I d ht] at h1
      exact h1.trans ((add_le_add_right (ih (t + 1) (by omega)) _).trans_eq
        (coordExpectedCostFrom_eq_add_succ M I d ht).symm)
private lemma expectedDPAt_eq_coordExpectedCostFrom_of_bellman
    [Fintype InitComm] [∀ s, Fintype (Incr s)] {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (hopt : ∀ (s : Fin T) (c : HistoryPrefix InitComm Incr s.val) (γs : PrescHistory Priv U s.val),
      (c, γs) ∈ (coordObsPMF M I d s.val (Nat.le_of_lt s.isLt)).support →
      dpQ M I T s.val (coordBelief M I d s.val (Nat.le_of_lt s.isLt) c γs) (d s c γs) =
        dpValue M I T s.val (coordBelief M I d s.val (Nat.le_of_lt s.isLt) c γs))
    (rem t : ℕ) (hrem : t + rem = T) :
    expectedDPAt M I d t (by omega) = coordExpectedCostFrom M I d t := by
  induction rem generalizing t with
  | zero =>
      obtain rfl : t = T := by omega
      simp [expectedDPAt, coordExpectedCostFrom_self]
  | succ k ih =>
      have ht : t < T := by omega
      have hstep : expectedDPAt M I d t (Nat.le_of_lt ht) =
          ∑ c : HistoryPrefix InitComm Incr t,
            let γs := reconstructPrescHistory d t (Nat.le_of_lt ht) c
            (coordCommPMF M I d t (Nat.le_of_lt ht) c).toReal *
              dpQ M I T t (coordBelief M I d t (Nat.le_of_lt ht) c γs) (d ⟨t, ht⟩ c γs) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : coordCommPMF M I d t (Nat.le_of_lt ht) c = 0
        · simp [hc]
        · have hsupp := (mem_support_coordCommPMF_iff_coordObsPMF M I d t (Nat.le_of_lt ht) c).mp
            ((PMF.mem_support_iff _ _).mpr hc)
          have hopt_c := hopt ⟨t, ht⟩ c (reconstructPrescHistory d t (Nat.le_of_lt ht) c) hsupp
          dsimp only at hopt_c ⊢; rw [hopt_c]
      rw [hstep, ← stageCost_add_nextExpectedDP_eq_sum_dpQ M I d ht, ih (t + 1) (by omega),
        ← coordExpectedCostFrom_eq_add_succ M I d ht]

/-- Dynamic-programming lower bound: for every coordination strategy `d`, `initExpectedDPValue` is
at most `coordExpectedCost M I d`. -/
theorem initExpectedDPValue_le_coordExpectedCost [Nonempty U] [∀ s, Finite (Priv s)]
    [Fintype InitComm] [∀ s, Fintype (Incr s)] {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    initExpectedDPValue M I T ≤ coordExpectedCost M I d := by
  simpa [expectedDPAt, initExpectedDPValue_def, coordExpectedCostFrom_zero] using
    expectedDPAt_le_coordExpectedCostFrom M I d T 0 (Nat.zero_add T)

/-- Dynamic-programming lower bound expressed via `coordObsPMF` and `coordBelief` at $t = 0$. -/
theorem sum_coordObsPMF_zero_dpValue_le_coordExpectedCost [Nonempty U] [∀ s, Finite (Priv s)]
    [Fintype InitComm] [∀ s, Fintype (Incr s)] {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T) :
    (∑ c₀ : InitComm, (coordObsPMF M I d 0 (Nat.zero_le T) (c₀, PUnit.unit)).toReal *
      dpValue M I T 0 (coordBelief M I d 0 (Nat.zero_le T) c₀ PUnit.unit)) ≤
      coordExpectedCost M I d := by
  rw [← initExpectedDPValue_eq_sum_coordObsPMF]
  exact initExpectedDPValue_le_coordExpectedCost M I d

/-- Any coordination strategy `d` whose prescription minimizes `dpQ` on every reachable observation
achieves `coordExpectedCost M I d = initExpectedDPValue M I T`. -/
theorem coordExpectedCost_eq_initExpectedDPValue_of_forall_mem_support
    [Fintype InitComm] [∀ s, Fintype (Incr s)] {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (hopt : ∀ (t : Fin T) (c : HistoryPrefix InitComm Incr t.val) (γs : PrescHistory Priv U t.val),
      (c, γs) ∈ (coordObsPMF M I d t.val (Nat.le_of_lt t.isLt)).support →
      dpQ M I T t.val (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs) (d t c γs) =
        dpValue M I T t.val (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs)) :
    coordExpectedCost M I d = initExpectedDPValue M I T := by
  symm
  simpa [expectedDPAt, initExpectedDPValue_def, coordExpectedCostFrom_zero] using
    expectedDPAt_eq_coordExpectedCostFrom_of_bellman M I d hopt T 0 (Nat.zero_add T)

/-- Sufficient Bellman optimality criterion: any coordination strategy minimizing `dpQ` at every
reachable coordinator observation is globally optimal (`IsOptimalCoord`). -/
theorem isOptimalCoord_of_forall_mem_support [Nonempty U] [∀ s, Finite (Priv s)]
    [Finite InitComm] [∀ s, Fintype (Incr s)] {T : ℕ} (d : CoordStrategy Priv InitComm Incr U T)
    (hopt : ∀ (t : Fin T) (c : HistoryPrefix InitComm Incr t.val) (γs : PrescHistory Priv U t.val),
      (c, γs) ∈ (coordObsPMF M I d t.val (Nat.le_of_lt t.isLt)).support →
      dpQ M I T t.val (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs) (d t c γs) =
        dpValue M I T t.val (coordBelief M I d t.val (Nat.le_of_lt t.isLt) c γs)) :
    IsOptimalCoord M I d := by
  classical
  have hInit : Fintype InitComm := Fintype.ofFinite InitComm
  intro d'
  rw [coordExpectedCost_eq_initExpectedDPValue_of_forall_mem_support M I d hopt]
  exact initExpectedDPValue_le_coordExpectedCost M I d'

variable [Nonempty U] [∀ s, Finite (Priv s)] [∀ s, Fintype (Incr s)]

/-- Minimizing prescription $\gamma^*_t(\pi_t) \in \arg\min_{\gamma \in \mathcal{B}_t}
Q_t(\pi_t, \gamma)$ selected at stage $t \in \mathrm{Fin}\,T$ and belief $\pi_t$. -/
noncomputable def dpOptimalPresc (T : ℕ) (t : Fin T) (π : CoordBelief X₀ X Priv t.val) :
    Prescription Priv U t.val :=
  (exists_isLeast_dpQ M I t.isLt π).choose
lemma isLeast_dpQ_dpOptimalPresc (T : ℕ) (t : Fin T) (π : CoordBelief X₀ X Priv t.val) :
    IsLeast (Set.range (dpQ M I T t.val π)) (dpQ M I T t.val π (dpOptimalPresc M I T t π)) :=
  (exists_isLeast_dpQ M I t.isLt π).choose_spec
@[simp, grind =]
theorem dpQ_dpOptimalPresc (T : ℕ) (t : Fin T) (π : CoordBelief X₀ X Priv t.val) :
    dpQ M I T t.val π (dpOptimalPresc M I T t π) = dpValue M I T t.val π := by
  rw [dpValue_eq_sInf M I t.isLt π, (isLeast_dpQ_dpOptimalPresc M I T t π).csInf_eq]
theorem dpQ_dpOptimalPresc_le (T : ℕ) (t : Fin T) (π : CoordBelief X₀ X Priv t.val)
    (γ : Prescription Priv U t.val) :
    dpQ M I T t.val π (dpOptimalPresc M I T t π) ≤ dpQ M I T t.val π γ :=
  (isLeast_dpQ_dpOptimalPresc M I T t π).2 ⟨γ, rfl⟩

/-- Optimal belief-based coordination strategy recursively tracking $\Pi_t$ via `trackedBelief`
and selecting `dpOptimalPresc` at each stage. -/
noncomputable def dpCoordStrategy (T : ℕ) : CoordStrategy Priv InitComm Incr U T :=
  fun t c γs ↦ dpOptimalPresc M I T t (trackedBelief M I t.val c γs)
lemma dpCoordStrategy_def (T : ℕ) :
    dpCoordStrategy M I T = fun t c γs ↦ dpOptimalPresc M I T t (trackedBelief M I t.val c γs) :=
  rfl
@[simp, grind =]
lemma dpCoordStrategy_apply (T : ℕ) (t : Fin T) (c : HistoryPrefix InitComm Incr t.val)
    (γs : PrescHistory Priv U t.val) :
    dpCoordStrategy M I T t c γs = dpOptimalPresc M I T t (trackedBelief M I t.val c γs) := rfl

/-- The belief-based coordination strategy `dpCoordStrategy` achieves expected cost equal to
`initExpectedDPValue M I T`. -/
theorem coordExpectedCost_dpCoordStrategy_eq [Fintype InitComm] (T : ℕ) :
    coordExpectedCost M I (dpCoordStrategy M I T) = initExpectedDPValue M I T := by
  refine coordExpectedCost_eq_initExpectedDPValue_of_forall_mem_support M I _ fun t c γs hsupp ↦ ?_
  rw [dpCoordStrategy_apply, ← coordBelief_eq_trackedBelief M I _ (Nat.le_of_lt t.isLt) hsupp,
    dpQ_dpOptimalPresc]

/-- `dpCoordStrategy M I T` is an optimal coordination strategy. -/
theorem isOptimalCoord_dpCoordStrategy [Finite InitComm] (T : ℕ) :
    IsOptimalCoord M I (dpCoordStrategy M I T) := by
  refine isOptimalCoord_of_forall_mem_support M I _ fun t c γs hsupp ↦ ?_
  rw [dpCoordStrategy_apply, ← coordBelief_eq_trackedBelief M I _ (Nat.le_of_lt t.isLt) hsupp,
    dpQ_dpOptimalPresc]

/-- `symOfCoord (dpCoordStrategy M I T)` is an optimal symmetric behavioral strategy. -/
theorem isOptimalSymmetric_symOfCoord_dpCoordStrategy [Finite InitComm] (T : ℕ) :
    IsOptimalSymmetric M I (symOfCoord (dpCoordStrategy M I T)) :=
  (isOptimalSymmetric_symOfCoord_iff M I).mpr (isOptimalCoord_dpCoordStrategy M I T)

/-- Every optimal coordination strategy achieves expected cost equal to `initExpectedDPValue`. -/
theorem IsOptimalCoord.coordExpectedCost_eq_initExpectedDPValue
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    [Fintype InitComm] {T : ℕ} {d : CoordStrategy Priv InitComm Incr U T}
    (hd : IsOptimalCoord M I d) : coordExpectedCost M I d = initExpectedDPValue M I T :=
  (hd.coordExpectedCost_eq (isOptimalCoord_dpCoordStrategy M I T)).trans
    (coordExpectedCost_dpCoordStrategy_eq M I T)

/-- Every optimal symmetric behavioral strategy achieves expected cost equal to
`initExpectedDPValue`. -/
theorem IsOptimalSymmetric.expectedCost_eq_initExpectedDPValue
    {M : DecentralizedTeam X₀ X U W₀ W} {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr}
    [Fintype InitComm] {T : ℕ} {g : AgentStrategy Priv InitComm Incr U T}
    (hg : IsOptimalSymmetric M I g) : expectedCost M I g g = initExpectedDPValue M I T :=
  (optimalExpectedCost_eq_optimalCoordExpectedCost M I hg
    (isOptimalCoord_dpCoordStrategy M I T)).trans (coordExpectedCost_dpCoordStrategy_eq M I T)
end VerificationAndSynthesis
end Papers.arxiv_2307_07150
