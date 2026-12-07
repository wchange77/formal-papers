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

public import Papers.arxiv_2307_07150.FactoredDP

/-!
# Equivalence of Delayed and Action-Shared Information Under State-Independent Local Dynamics

This module formalizes under standard Lean axioms the specialized two-agent team dynamics in
which each agent's local state transition depends on the current shared state, joint control
action, and local disturbance, but not on the agent's current local state. Under this assumption,
both one-step delayed sharing (`infoP1a`) and action-shared current-state information (`infoP1c`)
induce the same state-independent next-stage coordinator marginal belief $\hat{\eta}_t(x^0_t, u_t)$,
identical coordinator dynamic-programming value and action-value functions, and equivalent optimal
symmetric behavioral strategies and optimal expected costs.

## Main declarations

- `Papers.arxiv_2307_07150.DecentralizedTeam.ofStepLocalIndep`,
  `Papers.arxiv_2307_07150.stepLocal_indep_of_eq_fLoc`: team constructor and invariance helper
  for local transitions given directly by $f_t(x^0_t, u_t, w^i_t)$.
- `Papers.arxiv_2307_07150.hatEta`, `Papers.arxiv_2307_07150.hatEta_eq_map`,
  `Papers.arxiv_2307_07150.hatEta_eq_map_fLoc`,
  `Papers.arxiv_2307_07150.etaP1a₁_eq_hatEta`, `Papers.arxiv_2307_07150.etaP1a₂_eq_hatEta`,
  `Papers.arxiv_2307_07150.etaP1c₁_eq_hatEta`, `Papers.arxiv_2307_07150.etaP1c₂_eq_hatEta`,
  `Papers.arxiv_2307_07150.coordMarginal₁_infoP1a_succ_eq_hatEta`,
  `Papers.arxiv_2307_07150.coordMarginal₂_infoP1a_succ_eq_hatEta`,
  `Papers.arxiv_2307_07150.coordMarginal₁_infoP1c_succ_eq_hatEta`,
  `Papers.arxiv_2307_07150.coordMarginal₂_infoP1c_succ_eq_hatEta`: state-independent local
  belief map $\hat{\eta}_t(x^0_t, u_t)$ and equality of updated coordinator marginal beliefs on
  arbitrary discrete spaces.
- `Papers.arxiv_2307_07150.tsum_stepIncrPMF_infoP1a_factored_eq`,
  `Papers.arxiv_2307_07150.sum_toReal_stepIncrPMF_infoP1a_factored_eq`,
  `Papers.arxiv_2307_07150.dpQP1a_eq_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.dpQP1c_eq_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.dpValueP1a_eq_sInf_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.dpValueP1c_eq_sInf_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.dpValueP1a_eq_dpValueP1c_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.dpQP1a_eq_dpQP1c_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.initExpectedDPValue_infoP1a_eq_infoP1c_of_stepLocal_indep`:
  specialized Bellman equations and equality of coordinator dynamic-programming value functions.
- `Papers.arxiv_2307_07150.isOptimalSymmetric_of_liftStrategyP1cToP1a`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep`,
  `Papers.arxiv_2307_07150.isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_fLoc`,
  `Papers.arxiv_2307_07150.optimalExpectedCost_infoP1a_eq_infoP1c_of_fLoc`,
  `Papers.arxiv_2307_07150.specDynBenchmarkTeam`: optimality equivalence between `infoP1c` and
  `infoP1a`, equality of optimal symmetric expected costs, and non-vacuity benchmark instantiation.

## Source correspondence

Source files: `main.tex`, `AppendixE.tex`, and `appendix_ac.tex`
(`arXiv:2307.07150v1`):

- Section V-A, Equations (24)–(25) & Lemma 6 (`\eqref{eq:dyna_global2}`–`\eqref{eq:dyna2}`,
  `main.tex:871-887`): `DecentralizedTeam.ofStepLocalIndep`,
  `stepLocal_indep_of_eq_fLoc`, `isOptimalSymmetric_of_liftStrategyP1cToP1a`,
  `isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep`,
  `optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep`,
  `isOptimalSymmetric_liftStrategyP1cToP1a_dpCoordStrategy_of_stepLocal_indep`,
  `isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_fLoc`,
  `optimalExpectedCost_infoP1a_eq_infoP1c_of_fLoc`.
- Appendix II (`\label{App:lemma_special_dyn}`, `\eqref{coord:prob1a}`, `\eqref{coord:prob1c}`,
  `AppendixE.tex:1-27`) & Appendix V, Belief-Update Lemma (`\label{LEM:UPDATEspecdyn}`,
  `appendix_ac.tex:16-36`): `hatEta`, `hatEta_eq_map`, `hatEta_eq_map_fLoc`, `etaP1a₁_eq_hatEta`,
  `etaP1a₂_eq_hatEta`, `etaP1c₁_eq_hatEta`, `etaP1c₂_eq_hatEta`,
  `beliefUpdate_infoP1a_factored_of_stepLocal_indep`,
  `beliefUpdate_infoP1c_factored_of_stepLocal_indep`, `coordMarginal₁_infoP1a_succ_eq_hatEta`,
  `coordMarginal₂_infoP1a_succ_eq_hatEta`, `coordBelief_infoP1a_succ_eq_factored_hatEta`,
  `coordMarginal₁_infoP1c_succ_eq_hatEta`, `coordMarginal₂_infoP1c_succ_eq_hatEta`,
  `coordBelief_infoP1c_succ_eq_factored_hatEta`.
- Appendix V, Specialized DP Corollary (`\label{thm:dpspecial_dyna}`, `\eqref{eq:DP1}`,
  `\eqref{eq:DP2}`, `appendix_ac.tex:48-58`) & Value-Function Equality (`appendix_ac.tex:72-100`):
  `tsum_stepIncrPMF_infoP1a_factored_eq`, `sum_toReal_stepIncrPMF_infoP1a_factored_eq`,
  `dpQP1a_eq_of_stepLocal_indep`, `dpQP1a_eq_sum_infoP1c_of_stepLocal_indep`,
  `dpQP1c_eq_of_stepLocal_indep`, `dpValueP1a_eq_sInf_of_stepLocal_indep`,
  `dpValueP1c_eq_sInf_of_stepLocal_indep`, `dpValueP1a_eq_dpValueP1c_of_stepLocal_indep`,
  `dpQP1a_eq_dpQP1c_of_stepLocal_indep`,
  `initExpectedDPValue_infoP1a_eq_infoP1c_of_stepLocal_indep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

/-! ### Specialized Local-State-Independent Dynamics and Belief Map $\hat{\eta}_t$ -/

section HatEtaAndBeliefUpdate

variable {X₀ X U W₀ W : Type*}

/-- Constructs a two-agent `DecentralizedTeam` whose local state transition map
$f_t(x^0_t, u_t, w^i_t)$ does not depend on the agent's current local state. -/
@[simps]
def DecentralizedTeam.ofStepLocalIndep
    (initShared : PMF X₀) (initLocal : PMF X) (distShared : PMF W₀) (distLocal : PMF W)
    (stepShared : ℕ → X₀ → U × U → W₀ → X₀) (fLoc : ℕ → X₀ → U × U → W → X)
    (stageCost : ℕ → (X₀ × X × X) → U × U → ℝ) : DecentralizedTeam X₀ X U W₀ W where
  initShared := initShared
  initLocal := initLocal
  distShared := distShared
  distLocal := distLocal
  stepShared := stepShared
  stepLocal t _ x₀ u w := fLoc t x₀ u w
  stageCost := stageCost

/-- Any team whose `stepLocal` factors through `fLoc : ℕ → X₀ → U × U → W → X` has local transitions
independent of the current local state. -/
lemma stepLocal_indep_of_eq_fLoc (M : DecentralizedTeam X₀ X U W₀ W)
    {fLoc : ℕ → X₀ → U × U → W → X}
    (hf : ∀ (t : ℕ) (x : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x x₀ u w = fLoc t x₀ u w) :
    ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w :=
  fun t x₁ x₂ x₀ u w ↦ (hf t x₁ x₀ u w).trans (hf t x₂ x₀ u w).symm

/-- Local transitions of `DecentralizedTeam.ofStepLocalIndep` are independent of the current local
state. -/
lemma DecentralizedTeam.stepLocal_ofStepLocalIndep_indep
    (initShared : PMF X₀) (initLocal : PMF X) (distShared : PMF W₀) (distLocal : PMF W)
    (stepShared : ℕ → X₀ → U × U → W₀ → X₀) (fLoc : ℕ → X₀ → U × U → W → X)
    (stageCost : ℕ → (X₀ × X × X) → U × U → ℝ)
    (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W) :
    (DecentralizedTeam.ofStepLocalIndep initShared initLocal distShared distLocal
      stepShared fLoc stageCost).stepLocal t x₁ x₀ u w =
    (DecentralizedTeam.ofStepLocalIndep initShared initLocal distShared distLocal
      stepShared fLoc stageCost).stepLocal t x₂ x₀ u w := rfl

/-- Next-stage local-state distribution $\hat{\eta}_t(x_0, u)$ induced by pushing `M.distLocal`
forward along `M.stepLocal` at a canonical support element of `M.initLocal`. Under local-state
independence of `M.stepLocal`, this coincides with `M.distLocal.map (M.stepLocal t x x₀ u)` for
every `x : X`. -/
noncomputable def hatEta (M : DecentralizedTeam X₀ X U W₀ W) (t : ℕ) (x₀ : X₀)
    (u : U × U) : PMF X :=
  M.distLocal.map (M.stepLocal t M.initLocal.support_nonempty.some x₀ u)

lemma hatEta_def (M : DecentralizedTeam X₀ X U W₀ W) (t : ℕ) (x₀ : X₀) (u : U × U) :
    hatEta M t x₀ u =
      M.distLocal.map (M.stepLocal t M.initLocal.support_nonempty.some x₀ u) := rfl

lemma hatEta_apply (M : DecentralizedTeam X₀ X U W₀ W) (t : ℕ) (x₀ : X₀) (u : U × U) (x' : X) :
    hatEta M t x₀ u x' =
      (M.distLocal.map (M.stepLocal t M.initLocal.support_nonempty.some x₀ u)) x' := rfl

/-- Under local-state-independent dynamics, `hatEta M t x₀ u` equals the pushforward of
`M.distLocal` under `M.stepLocal t x x₀ u` for any local state `x : X`. -/
theorem hatEta_eq_map (M : DecentralizedTeam X₀ X U W₀ W)
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x : X) (x₀ : X₀) (u : U × U) :
    hatEta M t x₀ u = M.distLocal.map (M.stepLocal t x x₀ u) := by
  rw [hatEta_def]; exact congrArg M.distLocal.map (funext fun w ↦ hstep t _ x x₀ u w)

/-- When `M.stepLocal` is given by a local-state-independent transition map `fLoc`, `hatEta`
coincides with `M.distLocal.map (fLoc t x₀ u)`. -/
theorem hatEta_eq_map_fLoc (M : DecentralizedTeam X₀ X U W₀ W) {fLoc : ℕ → X₀ → U × U → W → X}
    (hf : ∀ (t : ℕ) (x : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x x₀ u w = fLoc t x₀ u w)
    (t : ℕ) (x₀ : X₀) (u : U × U) :
    hatEta M t x₀ u = M.distLocal.map (fLoc t x₀ u) := by
  rw [hatEta_def]; exact congrArg M.distLocal.map (funext fun w ↦ hf t _ x₀ u w)

@[simp, grind =]
lemma hatEta_ofStepLocalIndep
    (initShared : PMF X₀) (initLocal : PMF X) (distShared : PMF W₀) (distLocal : PMF W)
    (stepShared : ℕ → X₀ → U × U → W₀ → X₀) (fLoc : ℕ → X₀ → U × U → W → X)
    (stageCost : ℕ → (X₀ × X × X) → U × U → ℝ) (t : ℕ) (x₀ : X₀) (u : U × U) :
    hatEta (DecentralizedTeam.ofStepLocalIndep initShared initLocal distShared distLocal
      stepShared fLoc stageCost) t x₀ u = distLocal.map (fLoc t x₀ u) := rfl

end HatEtaAndBeliefUpdate

/-! ### Coordinator Marginal Belief Updates on Arbitrary Discrete Spaces -/

section BeliefUpdateP1a

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Under local-state-independent dynamics, agent $1$'s marginal belief update `etaP1a₁` under
`infoP1a` equals `hatEta M t x₀ z.2.1` on arbitrary discrete spaces. -/
theorem etaP1a₁_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₁ : PMF X) (γ : Prescription (fun _ ↦ X) U t)
    (z : X₀ × (U × U) × (X × X)) :
    etaP1a₁ M t x₀ π₁ γ z = hatEta M t x₀ z.2.1 :=
  (etaP1a₁_def M t x₀ π₁ γ z).trans (hatEta_eq_map M hstep t z.2.2.1 x₀ z.2.1).symm

/-- Under local-state-independent dynamics, agent $2$'s marginal belief update `etaP1a₂` under
`infoP1a` equals `hatEta M t x₀ z.2.1` on arbitrary discrete spaces. -/
theorem etaP1a₂_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t)
    (z : X₀ × (U × U) × (X × X)) :
    etaP1a₂ M t x₀ π₂ γ z = hatEta M t x₀ z.2.1 :=
  (etaP1a₂_def M t x₀ π₂ γ z).trans (hatEta_eq_map M hstep t z.2.2.2 x₀ z.2.1).symm

/-- Under local-state-independent dynamics, the factored coordinator `beliefUpdate` in `infoP1a`
maps any reachable increment `z` to `factoredBeliefLocal z.1 (hatEta M t x₀ z.2.1)
(hatEta M t x₀ z.2.1)`. -/
theorem beliefUpdate_infoP1a_factored_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t)
    {z : X₀ × (U × U) × (X × X)}
    (hz : z ∈ (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    beliefUpdate M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      factoredBeliefLocal z.1 (hatEta M t x₀ z.2.1) (hatEta M t x₀ z.2.1) := by
  rw [beliefUpdate_infoP1a_factored M t x₀ π₁ π₂ γ hz,
    etaP1a₁_eq_hatEta M hstep, etaP1a₂_eq_hatEta M hstep]

/-- Along every reachable stage-$(t + 1)$ coordinator observation under any coordination strategy
`d` in `infoP1a`, agent $1$'s coordinator marginal belief equals `hatEta M t (currentShared c)
z.2.1`. -/
theorem coordMarginal₁_infoP1a_succ_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {z : X₀ × (U × U) × (X × X)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1a M) d (t + 1) ht).support) :
    coordMarginal₁ M (infoP1a M) d (t + 1) ht (c, z) (γs, γ) =
      hatEta M t (currentShared c) z.2.1 := by
  rw [coordMarginal₁_infoP1a_succ M d ht hsupp, etaP1a₁_eq_hatEta M hstep]

/-- Along every reachable stage-$(t + 1)$ coordinator observation under any coordination strategy
`d` in `infoP1a`, agent $2$'s coordinator marginal belief equals `hatEta M t (currentShared c)
z.2.1`. -/
theorem coordMarginal₂_infoP1a_succ_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {z : X₀ × (U × U) × (X × X)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1a M) d (t + 1) ht).support) :
    coordMarginal₂ M (infoP1a M) d (t + 1) ht (c, z) (γs, γ) =
      hatEta M t (currentShared c) z.2.1 := by
  rw [coordMarginal₂_infoP1a_succ M d ht hsupp, etaP1a₂_eq_hatEta M hstep]

/-- Along every reachable stage-$(t + 1)$ coordinator observation in `infoP1a`, the full
coordinator belief factors into `z.1` and two copies of `hatEta M t (currentShared c) z.2.1`. -/
theorem coordBelief_infoP1a_succ_eq_factored_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T)
    {t : ℕ} (ht : t + 1 ≤ T)
    {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t} {z : X₀ × (U × U) × (X × X)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1a M) d (t + 1) ht).support) :
    coordBelief M (infoP1a M) d (t + 1) ht (c, z) (γs, γ) =
      factoredBeliefLocal z.1 (hatEta M t (currentShared c) z.2.1)
        (hatEta M t (currentShared c) z.2.1) := by
  rw [coordBelief_infoP1a_eq_factored M d ht hsupp, currentShared_succ,
    coordMarginal₁_infoP1a_succ_eq_hatEta M hstep d ht hsupp,
    coordMarginal₂_infoP1a_succ_eq_hatEta M hstep d ht hsupp]

end BeliefUpdateP1a

section BeliefUpdateP1c

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

private lemma tsum_pi_mul_presc_ne_top {t : ℕ} (π : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (u_i : U) :
    (∑' x_t : X, π x_t * γ x_t u_i) ≠ ∞ := by
  have hle : (∑' x_t : X, π x_t * γ x_t u_i) ≤ 1 :=
    (tsum_le_tsum fun x_t ↦
      mul_le_of_le_one_right' ((γ x_t).coe_le_one u_i)).trans_eq π.tsum_coe
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)

private lemma etaWeightP1c_eq_tsum_mul_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π : PMF X) (γ : Prescription (fun _ ↦ X) U t)
    (u : U × U) (u_i : U) (x' : X) :
    etaWeightP1c M t x₀ π γ u u_i x' =
      (∑' x_t : X, π x_t * γ x_t u_i) * hatEta M t x₀ u x' := by
  rw [etaWeightP1c_def]
  have hmap : ∀ x_t : X,
      (M.distLocal.map (M.stepLocal t x_t x₀ u)) x' = hatEta M t x₀ u x' :=
    fun x_t ↦ by rw [← hatEta_eq_map M hstep t x_t x₀ u]
  simp_rw [hmap, ENNReal.tsum_mul_right]

private lemma mul_sum_inv_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π : PMF X) (γ : Prescription (fun _ ↦ X) U t)
    (u : U × U) {u_i : U} (hs0 : (∑' x_t : X, π x_t * γ x_t u_i) ≠ 0) (x' : X) :
    etaWeightP1c M t x₀ π γ u u_i x' * (∑' y' : X, etaWeightP1c M t x₀ π γ u u_i y')⁻¹ =
      hatEta M t x₀ u x' := by
  rw [etaWeightP1c_eq_tsum_mul_hatEta M hstep, tsum_etaWeightP1c_eq]
  set s := ∑' x_t : X, π x_t * γ x_t u_i
  calc (s * hatEta M t x₀ u x') * s⁻¹
      = (s * s⁻¹) * hatEta M t x₀ u x' := by ac_rfl
    _ = hatEta M t x₀ u x' := by
        rw [ENNReal.mul_inv_cancel hs0 (tsum_pi_mul_presc_ne_top π γ u_i), one_mul]

/-- Under local-state-independent dynamics, agent $1$'s marginal belief update `etaP1c₁` under
`infoP1c` equals `hatEta M t x₀ z.2` at every reachable common-information increment `z` on
arbitrary discrete spaces. -/
theorem etaP1c₁_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) {z : X₀ × (U × U)}
    (hz : z ∈ (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    etaP1c₁ M t x₀ π₁ γ z = hatEta M t x₀ z.2 := by
  have hz_ne := (PMF.mem_support_iff _ _).mp hz
  rw [stepIncrPMF_infoP1c_factored_apply] at hz_ne
  have hs₁ : (∑' x₁ : X, π₁ x₁ * γ x₁ z.2.1) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hz_ne)
  have hw₁ : (∑' x' : X, etaWeightP1c M t x₀ π₁ γ z.2 z.2.1 x') ≠ 0 := by
    rwa [tsum_etaWeightP1c_eq]
  ext x'; rw [etaP1c₁_apply_of_ne_zero M t x₀ π₁ γ z hw₁ x']
  exact mul_sum_inv_eq_hatEta M hstep t x₀ π₁ γ z.2 hs₁ x'

/-- Under local-state-independent dynamics, agent $2$'s marginal belief update `etaP1c₂` under
`infoP1c` equals `hatEta M t x₀ z.2` at every reachable common-information increment `z` on
arbitrary discrete spaces. -/
theorem etaP1c₂_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) {z : X₀ × (U × U)}
    (hz : z ∈ (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    etaP1c₂ M t x₀ π₂ γ z = hatEta M t x₀ z.2 := by
  have hz_ne := (PMF.mem_support_iff _ _).mp hz
  rw [stepIncrPMF_infoP1c_factored_apply] at hz_ne
  have hs₂ : (∑' x₂ : X, π₂ x₂ * γ x₂ z.2.2) ≠ 0 := right_ne_zero_of_mul hz_ne
  have hw₂ : (∑' x' : X, etaWeightP1c M t x₀ π₂ γ z.2 z.2.2 x') ≠ 0 := by
    rwa [tsum_etaWeightP1c_eq]
  ext x'; rw [etaP1c₂_apply_of_ne_zero M t x₀ π₂ γ z hw₂ x']
  exact mul_sum_inv_eq_hatEta M hstep t x₀ π₂ γ z.2 hs₂ x'

/-- Under local-state-independent dynamics, the factored coordinator `beliefUpdate` in `infoP1c`
maps any reachable increment `z` to `factoredBeliefLocal z.1 (hatEta M t x₀ z.2)
(hatEta M t x₀ z.2)`. -/
theorem beliefUpdate_infoP1c_factored_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) {z : X₀ × (U × U)}
    (hz : z ∈ (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ).support) :
    beliefUpdate M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z =
      factoredBeliefLocal z.1 (hatEta M t x₀ z.2) (hatEta M t x₀ z.2) := by
  rw [beliefUpdate_infoP1c_factored M t x₀ π₁ π₂ γ hz,
    etaP1c₁_eq_hatEta M hstep t x₀ π₁ π₂ γ hz, etaP1c₂_eq_hatEta M hstep t x₀ π₁ π₂ γ hz]

/-- Along every reachable stage-$(t + 1)$ coordinator observation under any coordination strategy
`d` in `infoP1c`, agent $1$'s coordinator marginal belief equals `hatEta M t (currentShared c)
z.2`. -/
theorem coordMarginal₁_infoP1c_succ_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    {t : ℕ} (ht : t + 1 ≤ T) {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1c M) d (t + 1) ht).support) :
    coordMarginal₁ M (infoP1c M) d (t + 1) ht (c, z) (γs, γ) =
      hatEta M t (currentShared c) z.2 := by
  obtain ⟨-, hc, hz, -⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1c M) d ht hsupp
  rw [coordBelief_infoP1c_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz
  rw [coordMarginal₁_infoP1c_succ M d ht hsupp,
    etaP1c₁_eq_hatEta M hstep t (currentShared c) _ _ γ hz]

/-- Along every reachable stage-$(t + 1)$ coordinator observation under any coordination strategy
`d` in `infoP1c`, agent $2$'s coordinator marginal belief equals `hatEta M t (currentShared c)
z.2`. -/
theorem coordMarginal₂_infoP1c_succ_eq_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    {t : ℕ} (ht : t + 1 ≤ T) {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1c M) d (t + 1) ht).support) :
    coordMarginal₂ M (infoP1c M) d (t + 1) ht (c, z) (γs, γ) =
      hatEta M t (currentShared c) z.2 := by
  obtain ⟨-, hc, hz, -⟩ := coordBelief_succ_eq_beliefUpdate M (infoP1c M) d ht hsupp
  rw [coordBelief_infoP1c_eq_factored M d (Nat.le_of_succ_le ht) hc] at hz
  rw [coordMarginal₂_infoP1c_succ M d ht hsupp,
    etaP1c₂_eq_hatEta M hstep t (currentShared c) _ _ γ hz]

/-- Along every reachable stage-$(t + 1)$ coordinator observation in `infoP1c`, the full
coordinator belief factors into `z.1` and two copies of `hatEta M t (currentShared c) z.2`. -/
theorem coordBelief_infoP1c_succ_eq_factored_hatEta
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (d : CoordStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    {t : ℕ} (ht : t + 1 ≤ T) {c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t} {z : X₀ × (U × U)}
    {γs : PrescHistory (fun _ ↦ X) U t} {γ : Prescription (fun _ ↦ X) U t}
    (hsupp : ((c, z), (γs, γ)) ∈ (coordObsPMF M (infoP1c M) d (t + 1) ht).support) :
    coordBelief M (infoP1c M) d (t + 1) ht (c, z) (γs, γ) =
      factoredBeliefLocal z.1 (hatEta M t (currentShared c) z.2)
        (hatEta M t (currentShared c) z.2) := by
  rw [coordBelief_infoP1c_eq_factored M d ht hsupp, currentShared_succ,
    coordMarginal₁_infoP1c_succ_eq_hatEta M hstep d ht hsupp,
    coordMarginal₂_infoP1c_succ_eq_hatEta M hstep d ht hsupp]

end BeliefUpdateP1c

/-! ### Specialized Bellman Equations and Value-Function Equality -/

section SpecializedBellmanAndValues

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

/-- Summing the one-step common-increment distribution `stepIncrPMF` of `infoP1a` over the delayed
local state pair $x_{1,2} \in X \times X$ recovers `stepIncrPMF` of `infoP1c` on arbitrary discrete
spaces. -/
theorem tsum_stepIncrPMF_infoP1a_factored_eq (t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) (x₀' : X₀) (u : U × U) :
    (∑' x₁₂ : X × X,
      stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u, x₁₂)) =
      stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u) := by
  have hterm : ∀ x₁ x₂ : X,
      stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u, (x₁, x₂)) =
        (M.distShared.map (M.stepShared t x₀ u)) x₀' *
          ((π₁ x₁ * γ x₁ u.1) * (π₂ x₂ * γ x₂ u.2)) :=
    fun x₁ x₂ ↦ by rw [stepIncrPMF_infoP1a_factored_apply]; ac_rfl
  rw [tsum_prod' (f := fun x₁₂ : X × X ↦
      stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u, x₁₂))]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, stepIncrPMF_infoP1c_factored_apply, mul_assoc]

/-- Finite-space real-valued marginalization identity summing
`(stepIncrPMF M (infoP1a M) ...).toReal` over $x_{1,2} \in X \times X$ to recover
`(stepIncrPMF M (infoP1c M) ...).toReal`. -/
theorem sum_toReal_stepIncrPMF_infoP1a_factored_eq [Fintype X] (t : ℕ) (x₀ : X₀)
    (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) (x₀' : X₀) (u : U × U) :
    (∑ x₁₂ : X × X,
      (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u, x₁₂)).toReal) =
      (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ (x₀', u)).toReal := by
  rw [← tsum_stepIncrPMF_infoP1a_factored_eq M t x₀ π₁ π₂ γ x₀' u, tsum_fintype,
    ENNReal.toReal_sum fun x₁₂ _ ↦
      (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ).apply_ne_top _]

variable [Fintype X₀] [Fintype X] [Fintype U]

/-- Under local-state-independent dynamics, the factored Bellman action-value function `dpQP1a`
expands with next-stage marginal beliefs equal to `hatEta M t x₀ z.2.1`. -/
theorem dpQP1a_eq_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1a M T t x₀ π₁ π₂ γ =
      (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U) × (X × X),
        (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
          dpValueP1a M T (t + 1) z.1 (hatEta M t x₀ z.2.1) (hatEta M t x₀ z.2.1) := by
  rw [dpQP1a_eq]; congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by rw [etaP1a₁_eq_hatEta M hstep, etaP1a₂_eq_hatEta M hstep]

/-- Summing out the delayed local state pair in `dpQP1a_eq_of_stepLocal_indep` expresses `dpQP1a`
directly as an expectation over `(x₀', u) : X₀ × (U × U)` weighted by `stepIncrPMF` of `infoP1c`. -/
theorem dpQP1a_eq_sum_infoP1c_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1a M T t x₀ π₁ π₂ γ =
      (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U),
        (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
          dpValueP1a M T (t + 1) z.1 (hatEta M t x₀ z.2) (hatEta M t x₀ z.2) := by
  rw [dpQP1a_eq_of_stepLocal_indep M hstep]; congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only; rw [← Finset.sum_mul, sum_toReal_stepIncrPMF_infoP1a_factored_eq]

/-- Under local-state-independent dynamics, the factored Bellman action-value function `dpQP1c`
expands with next-stage marginal beliefs equal to `hatEta M t x₀ z.2`. -/
theorem dpQP1c_eq_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1c M T t x₀ π₁ π₂ γ =
      (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U),
        (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
          dpValueP1c M T (t + 1) z.1 (hatEta M t x₀ z.2) (hatEta M t x₀ z.2) := by
  rw [dpQP1c_eq]; congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z = 0
  · simp [hz]
  · have hsupp := (PMF.mem_support_iff _ _).mpr hz
    rw [etaP1c₁_eq_hatEta M hstep t x₀ π₁ π₂ γ hsupp,
      etaP1c₂_eq_hatEta M hstep t x₀ π₁ π₂ γ hsupp]

/-- Specialized Bellman value-function recursion for `dpValueP1a` under local-state-independent
dynamics for $t < T$. -/
theorem dpValueP1a_eq_sInf_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T t : ℕ} (ht : t < T) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1a M T t x₀ π₁ π₂ =
      sInf (Set.range fun γ : Prescription (fun _ ↦ X) U t ↦
        (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
          ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
            M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
        ∑ z : X₀ × (U × U) × (X × X),
          (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
            dpValueP1a M T (t + 1) z.1 (hatEta M t x₀ z.2.1) (hatEta M t x₀ z.2.1)) := by
  rw [dpValueP1a_eq_sInf M ht x₀ π₁ π₂]
  exact congrArg sInf
    (congrArg Set.range (funext (dpQP1a_eq_of_stepLocal_indep M hstep T t x₀ π₁ π₂)))

/-- Specialized Bellman value-function recursion for `dpValueP1c` under local-state-independent
dynamics for $t < T$. -/
theorem dpValueP1c_eq_sInf_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T t : ℕ} (ht : t < T) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1c M T t x₀ π₁ π₂ =
      sInf (Set.range fun γ : Prescription (fun _ ↦ X) U t ↦
        (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
          ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
            M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
        ∑ z : X₀ × (U × U),
          (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
            dpValueP1c M T (t + 1) z.1 (hatEta M t x₀ z.2) (hatEta M t x₀ z.2)) := by
  rw [dpValueP1c_eq_sInf M ht x₀ π₁ π₂]
  exact congrArg sInf
    (congrArg Set.range (funext (dpQP1c_eq_of_stepLocal_indep M hstep T t x₀ π₁ π₂)))

private lemma dpValueP1a_eq_dpValueP1c_aux
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T rem : ℕ) :
    ∀ (t : ℕ), T - t = rem → ∀ (x₀ : X₀) (π₁ π₂ : PMF X),
      dpValueP1a M T t x₀ π₁ π₂ = dpValueP1c M T t x₀ π₁ π₂ := by
  induction rem with
  | zero =>
      intro t hrem x₀ π₁ π₂
      have ht : T ≤ t := by omega
      rw [dpValueP1a_def, dpValueP1c_def, dpValue_of_le _ _ ht, dpValue_of_le _ _ ht]
  | succ k ih =>
      intro t hrem x₀ π₁ π₂
      have ht : t < T := by omega
      have hnext : T - (t + 1) = k := by omega
      have hq : dpQP1a M T t x₀ π₁ π₂ = dpQP1c M T t x₀ π₁ π₂ := by
        ext γ
        rw [dpQP1a_eq_sum_infoP1c_of_stepLocal_indep M hstep,
          dpQP1c_eq_of_stepLocal_indep M hstep]; congr 1
        exact Finset.sum_congr rfl fun z _ ↦ by rw [ih (t + 1) hnext]
      rw [dpValueP1a_eq_sInf M ht, dpValueP1c_eq_sInf M ht, hq]

/-- Under local-state-independent dynamics, the coordinator factored dynamic-programming value
functions for `infoP1a` and `infoP1c` coincide at every horizon $T$, stage $t$, shared state
$x_0$, and marginal beliefs $\pi_1, \pi_2$. -/
theorem dpValueP1a_eq_dpValueP1c_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1a M T t x₀ π₁ π₂ = dpValueP1c M T t x₀ π₁ π₂ :=
  dpValueP1a_eq_dpValueP1c_aux M hstep T (T - t) t rfl x₀ π₁ π₂

/-- Under local-state-independent dynamics, the coordinator factored Bellman action-value functions
`dpQP1a` and `dpQP1c` coincide at every stage, factored belief, and prescription. -/
theorem dpQP1a_eq_dpQP1c_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1a M T t x₀ π₁ π₂ γ = dpQP1c M T t x₀ π₁ π₂ γ := by
  rw [dpQP1a_eq_sum_infoP1c_of_stepLocal_indep M hstep, dpQP1c_eq_of_stepLocal_indep M hstep]
  congr 1; exact Finset.sum_congr rfl fun z _ ↦ by
    rw [dpValueP1a_eq_dpValueP1c_of_stepLocal_indep M hstep]

/-- Under local-state-independent dynamics, the initial expected dynamic-programming value is
identical under `infoP1a` and `infoP1c`. -/
theorem initExpectedDPValue_infoP1a_eq_infoP1c_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w) (T : ℕ) :
    initExpectedDPValue M (infoP1a M) T = initExpectedDPValue M (infoP1c M) T := by
  rw [initExpectedDPValue_infoP1a_eq, initExpectedDPValue_infoP1c_eq]
  exact Finset.sum_congr rfl fun c₀ _ ↦ by rw [dpValueP1a_eq_dpValueP1c_of_stepLocal_indep M hstep]

end SpecializedBellmanAndValues

/-! ### Optimality Equivalence Between `infoP1a` and `infoP1c` -/

section OptimalityEquivalence

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)
  [Fintype X₀] [Fintype X] [Fintype U]

/-- For any team, if the lifted strategy `liftStrategyP1cToP1a g_c` is optimal symmetric in
`infoP1a`, then `g_c` is optimal symmetric in `infoP1c`. -/
theorem isOptimalSymmetric_of_liftStrategyP1cToP1a {T : ℕ}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hga : IsOptimalSymmetric M (infoP1a M) (liftStrategyP1cToP1a g_c)) :
    IsOptimalSymmetric M (infoP1c M) g_c := by
  intro h_c
  rw [← expectedCost_liftStrategyP1cToP1a_eq M g_c g_c,
    ← expectedCost_liftStrategyP1cToP1a_eq M h_c h_c]
  exact hga (liftStrategyP1cToP1a h_c)

/-- Under local-state-independent dynamics, a behavioral strategy `g_c` is optimal symmetric under
`infoP1c` if and only if its common-history lift `liftStrategyP1cToP1a g_c` is optimal symmetric
under `infoP1a`. -/
theorem isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w)
    {T : ℕ} (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    IsOptimalSymmetric M (infoP1c M) g_c ↔
      IsOptimalSymmetric M (infoP1a M) (liftStrategyP1cToP1a g_c) := by
  refine ⟨fun hgc ↦ ?_, isOptimalSymmetric_of_liftStrategyP1cToP1a M⟩
  obtain rfl | hT := Nat.eq_zero_or_pos T
  · intro h_a; simp [expectedCost_def]
  · have : Nonempty U :=
      ⟨(g_c ⟨0, hT⟩ M.initLocal.support_nonempty.some
        M.initShared.support_nonempty.some).support_nonempty.some⟩
    intro h_a
    calc expectedCost M (infoP1a M) (liftStrategyP1cToP1a g_c) (liftStrategyP1cToP1a g_c)
        = expectedCost M (infoP1c M) g_c g_c := expectedCost_liftStrategyP1cToP1a_eq M g_c g_c
      _ = initExpectedDPValue M (infoP1c M) T := hgc.expectedCost_eq_initExpectedDPValue
      _ = initExpectedDPValue M (infoP1a M) T :=
          (initExpectedDPValue_infoP1a_eq_infoP1c_of_stepLocal_indep M hstep T).symm
      _ ≤ coordExpectedCost M (infoP1a M) (coordOfSym h_a) :=
          initExpectedDPValue_le_coordExpectedCost M (infoP1a M) (coordOfSym h_a)
      _ = expectedCost M (infoP1a M) h_a h_a := coordExpectedCost_coordOfSym M (infoP1a M) h_a

/-- Under local-state-independent dynamics, optimal symmetric strategies in `infoP1a` and `infoP1c`
achieve identical expected cost. -/
theorem optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w) {T : ℕ}
    {g_a : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hga : IsOptimalSymmetric M (infoP1a M) g_a) (hgc : IsOptimalSymmetric M (infoP1c M) g_c) :
    expectedCost M (infoP1a M) g_a g_a = expectedCost M (infoP1c M) g_c g_c := by
  have hlift := (isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep M hstep g_c).mp hgc
  exact (hga.expectedCost_eq hlift).trans (expectedCost_liftStrategyP1cToP1a_eq M g_c g_c)

/-- Under local-state-independent dynamics and `[Nonempty U]`, lifting the dynamic-programming
optimal symmetric strategy synthesized for `infoP1c` yields an optimal symmetric strategy for
`infoP1a`. -/
theorem isOptimalSymmetric_liftStrategyP1cToP1a_dpCoordStrategy_of_stepLocal_indep [Nonempty U]
    (hstep : ∀ (t : ℕ) (x₁ x₂ : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x₁ x₀ u w = M.stepLocal t x₂ x₀ u w) (T : ℕ) :
    IsOptimalSymmetric M (infoP1a M)
      (liftStrategyP1cToP1a (symOfCoord (dpCoordStrategy M (infoP1c M) T))) :=
  (isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep M hstep _).mp
    (isOptimalSymmetric_symOfCoord_dpCoordStrategy M (infoP1c M) T)

/-- Specialization of `isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep` when
`M.stepLocal` is given directly via a local-state-independent map `fLoc`. -/
theorem isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_fLoc {fLoc : ℕ → X₀ → U × U → W → X}
    (hf : ∀ (t : ℕ) (x : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x x₀ u w = fLoc t x₀ u w)
    {T : ℕ} (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    IsOptimalSymmetric M (infoP1c M) g_c ↔
      IsOptimalSymmetric M (infoP1a M) (liftStrategyP1cToP1a g_c) :=
  isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep M
    (stepLocal_indep_of_eq_fLoc M hf) g_c

/-- Specialization of `optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep` when
`M.stepLocal` is given directly via a local-state-independent map `fLoc`. -/
theorem optimalExpectedCost_infoP1a_eq_infoP1c_of_fLoc {fLoc : ℕ → X₀ → U × U → W → X}
    (hf : ∀ (t : ℕ) (x : X) (x₀ : X₀) (u : U × U) (w : W),
      M.stepLocal t x x₀ u w = fLoc t x₀ u w) {T : ℕ}
    {g_a : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T}
    {g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hga : IsOptimalSymmetric M (infoP1a M) g_a) (hgc : IsOptimalSymmetric M (infoP1c M) g_c) :
    expectedCost M (infoP1a M) g_a g_a = expectedCost M (infoP1c M) g_c g_c :=
  optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep M
    (stepLocal_indep_of_eq_fLoc M hf) hga hgc

end OptimalityEquivalence

/-! ### Non-Vacuity Benchmark on a Controlled Binary Stochastic Team -/

section BenchmarkNonVacuity

/-- Concrete binary-state, binary-action stochastic team (`X₀ = Fin 2`, `X = Fin 2`, `U = Fin 2`)
with full-support disturbances and local dynamics $f_t(x^0_t, u_t, w^i_t) = x^0_t + u^1_t + u^2_t +
w^i_t \pmod 2$ depending nontrivially on $(x^0_t, u_t, w^i_t)$ while independent of $x^i_t$. -/
noncomputable def specDynBenchmarkTeam :
    DecentralizedTeam (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  let unif : PMF (Fin 2) :=
    (ProbabilityTheory.isProbDist_binaryPrior
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).toPMF
  DecentralizedTeam.ofStepLocalIndep unif unif unif unif
    (fun _ x₀ u w₀ ↦ x₀ + u.1 + w₀)
    (fun _ x₀ u w ↦ x₀ + u.1 + u.2 + w)
    (fun _ x u ↦ (if x.2.1 = u.1 then 0 else 1) + (if x.2.2 = u.2 then 0 else 1) +
      (if x.1 = u.1 + u.2 then 0 else 1))

/-- Explicit witness confirming that `specDynBenchmarkTeam.stepLocal` depends nontrivially on the
shared state `x₀`, joint action `u`, and local disturbance `w`, while satisfying local-state
independence. -/
theorem specDynBenchmarkTeam_stepLocal_nontrivial :
    (∀ (t : ℕ) (x₁ x₂ x₀ : Fin 2) (u : Fin 2 × Fin 2) (w : Fin 2),
      specDynBenchmarkTeam.stepLocal t x₁ x₀ u w =
        specDynBenchmarkTeam.stepLocal t x₂ x₀ u w) ∧
    specDynBenchmarkTeam.stepLocal 0 0 0 (0, 0) 0 ≠
      specDynBenchmarkTeam.stepLocal 0 0 1 (0, 0) 0 ∧
    specDynBenchmarkTeam.stepLocal 0 0 0 (0, 0) 0 ≠
      specDynBenchmarkTeam.stepLocal 0 0 0 (1, 0) 0 ∧
    specDynBenchmarkTeam.stepLocal 0 0 0 (0, 0) 0 ≠
      specDynBenchmarkTeam.stepLocal 0 0 0 (0, 0) 1 := by
  refine ⟨fun _ _ _ _ _ _ ↦ rfl, ?_, ?_, ?_⟩ <;> decide

/-- Optimal symmetric `infoP1c` strategy synthesized on `specDynBenchmarkTeam` over horizon
$T = 2$. -/
noncomputable def specDynBenchmarkOptP1c :
    AgentStrategy (fun _ ↦ Fin 2) (Fin 2) (fun _ ↦ Fin 2 × (Fin 2 × Fin 2)) (Fin 2) 2 :=
  symOfCoord (dpCoordStrategy specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam) 2)

/-- Concrete horizon-$2$ instantiation of
`isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep` and
`optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep` on `specDynBenchmarkTeam`. -/
theorem specDynBenchmark_delayedSharingEquivalence :
    (∀ g_c : AgentStrategy (fun _ ↦ Fin 2) (Fin 2)
        (fun _ ↦ Fin 2 × (Fin 2 × Fin 2)) (Fin 2) 2,
      IsOptimalSymmetric specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam) g_c ↔
        IsOptimalSymmetric specDynBenchmarkTeam (infoP1a specDynBenchmarkTeam)
          (liftStrategyP1cToP1a g_c)) ∧
    IsOptimalSymmetric specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam)
      specDynBenchmarkOptP1c ∧
    IsOptimalSymmetric specDynBenchmarkTeam (infoP1a specDynBenchmarkTeam)
      (liftStrategyP1cToP1a specDynBenchmarkOptP1c) ∧
    expectedCost specDynBenchmarkTeam (infoP1a specDynBenchmarkTeam)
        (liftStrategyP1cToP1a specDynBenchmarkOptP1c)
        (liftStrategyP1cToP1a specDynBenchmarkOptP1c) =
      expectedCost specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam)
        specDynBenchmarkOptP1c specDynBenchmarkOptP1c := by
  have hstep : ∀ (t : ℕ) (x₁ x₂ x₀ : Fin 2) (u : Fin 2 × Fin 2) (w : Fin 2),
      specDynBenchmarkTeam.stepLocal t x₁ x₀ u w =
        specDynBenchmarkTeam.stepLocal t x₂ x₀ u w := fun _ _ _ _ _ _ ↦ rfl
  have hiff := fun g_c ↦ isOptimalSymmetric_liftStrategyP1cToP1a_iff_of_stepLocal_indep
    specDynBenchmarkTeam hstep (T := 2) g_c
  have hopt_c : IsOptimalSymmetric specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam)
      specDynBenchmarkOptP1c :=
    isOptimalSymmetric_symOfCoord_dpCoordStrategy
      specDynBenchmarkTeam (infoP1c specDynBenchmarkTeam) 2
  have hopt_a := (hiff specDynBenchmarkOptP1c).mp hopt_c
  exact ⟨hiff, hopt_c, hopt_a,
    optimalExpectedCost_infoP1a_eq_infoP1c_of_stepLocal_indep
      specDynBenchmarkTeam hstep hopt_a hopt_c⟩

end BenchmarkNonVacuity

end Papers.arxiv_2307_07150
