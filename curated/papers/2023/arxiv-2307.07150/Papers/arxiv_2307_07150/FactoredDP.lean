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

public import Papers.arxiv_2307_07150.MarginalBeliefUpdate

/-!
# Factored Coordinator Dynamic Programming and Common-History Projection

This module formalizes under standard Lean axioms the factored coordinator dynamic-programming
value and action-value functions $V_t(x_0, \pi_1, \pi_2)$ and $Q_t(x_0, \pi_1, \pi_2, \gamma)$ and
their Bellman recursions for `infoP1a`, `infoP1b`, and `infoP1c`, together with the canonical
projection embedding `infoP1c` strategies into `infoP1a`.

## Main declarations

- `Papers.arxiv_2307_07150.dpValueP1a`, `Papers.arxiv_2307_07150.dpQP1a`,
  `Papers.arxiv_2307_07150.dpQP1a_eq`, `Papers.arxiv_2307_07150.initExpectedDPValue_infoP1a_eq`:
  factored coordinator DP value and Bellman expansion under `infoP1a`.
- `Papers.arxiv_2307_07150.dpValueP1b`, `Papers.arxiv_2307_07150.dpQP1b`,
  `Papers.arxiv_2307_07150.dpQP1b_eq`, `Papers.arxiv_2307_07150.initExpectedDPValue_infoP1b_eq`:
  factored coordinator DP value and Bellman expansion under `infoP1b`.
- `Papers.arxiv_2307_07150.dpValueP1c`, `Papers.arxiv_2307_07150.dpQP1c`,
  `Papers.arxiv_2307_07150.dpQP1c_eq`, `Papers.arxiv_2307_07150.initExpectedDPValue_infoP1c_eq`:
  factored coordinator DP value and Bellman expansion under `infoP1c`.
- `Papers.arxiv_2307_07150.forgetDelayedLocal`, `Papers.arxiv_2307_07150.liftStrategyP1cToP1a`,
  `Papers.arxiv_2307_07150.rollout_liftStrategyP1cToP1a_map`,
  `Papers.arxiv_2307_07150.stageStateActionPMF_liftStrategyP1cToP1a_eq`,
  `Papers.arxiv_2307_07150.ennrealExpectedCost_liftStrategyP1cToP1a_eq`,
  `Papers.arxiv_2307_07150.expectedCost_liftStrategyP1cToP1a_eq`: projection of delayed-sharing
  common histories to action-shared common histories and cost-preserving strategy embedding from
  `infoP1c` into `infoP1a`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.07150v1`):

- Section III, post-Lemma 3 factored DP specialization (`main.tex:543-545`): `dpValueP1a`,
  `dpQP1a`, `dpQP1a_eq`, `initExpectedDPValue_infoP1a_eq`, `dpValueP1b`, `dpQP1b`, `dpQP1b_eq`,
  `initExpectedDPValue_infoP1b_eq`, `dpValueP1c`, `dpQP1c`, `dpQP1c_eq`,
  `initExpectedDPValue_infoP1c_eq`.
- Section V, common-information comparison between `infoP1a` and `infoP1c` (`main.tex:836`):
  `forgetDelayedLocal`, `liftStrategyP1cToP1a`, `rollout_liftStrategyP1cToP1a_map`,
  `stageStateActionPMF_liftStrategyP1cToP1a_eq`, `ennrealExpectedCost_liftStrategyP1cToP1a_eq`,
  `expectedCost_liftStrategyP1cToP1a_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

section FactoredDP_P1a

variable {X₀ X U : Type u} {W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)
  [Fintype X₀] [Fintype X] [Fintype U]

/-- Factored coordinator dynamic-programming value function $V_t(x_0, \pi_1, \pi_2)$ under
`infoP1a`. -/
noncomputable def dpValueP1a (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) : ℝ :=
  dpValue M (infoP1a M) T t (factoredBeliefLocal x₀ π₁ π₂)
lemma dpValueP1a_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1a M T t x₀ π₁ π₂ = dpValue M (infoP1a M) T t (factoredBeliefLocal x₀ π₁ π₂) := rfl

/-- Factored coordinator action-value function $Q_t(x_0, \pi_1, \pi_2, \gamma)$ under `infoP1a`. -/
noncomputable def dpQP1a (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) : ℝ :=
  dpQ M (infoP1a M) T t (factoredBeliefLocal x₀ π₁ π₂) γ
lemma dpQP1a_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1a M T t x₀ π₁ π₂ γ = dpQ M (infoP1a M) T t (factoredBeliefLocal x₀ π₁ π₂) γ := rfl

@[simp, grind =]
lemma dpValueP1a_self (T : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) : dpValueP1a M T T x₀ π₁ π₂ = 0 :=
  dpValue_self M (infoP1a M) T _

theorem dpValueP1a_eq_sInf {T t : ℕ} (ht : t < T) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1a M T t x₀ π₁ π₂ = sInf (Set.range (dpQP1a M T t x₀ π₁ π₂)) :=
  dpValue_eq_sInf M (infoP1a M) ht _

/-- Factored Bellman `Q`-expansion for `infoP1a`. -/
theorem dpQP1a_eq (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1a M T t x₀ π₁ π₂ γ =
      (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U) × (X × X),
        (stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
          dpValueP1a M T (t + 1) z.1 (etaP1a₁ M t x₀ π₁ γ z) (etaP1a₂ M t x₀ π₂ γ z) := by
  rw [dpQP1a_def, dpQ_def, stepExpectedCost_factoredBeliefLocal]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : stepIncrPMF M (infoP1a M) t (factoredBeliefLocal x₀ π₁ π₂) γ z = 0
  · simp [hz]
  · rw [beliefUpdate_infoP1a_factored M t x₀ π₁ π₂ γ ((PMF.mem_support_iff _ _).mpr hz),
      dpValueP1a_def]

/-- Initial expected DP value under `infoP1a` in terms of `dpValueP1a`. -/
theorem initExpectedDPValue_infoP1a_eq (T : ℕ) :
    initExpectedDPValue M (infoP1a M) T =
      ∑ c₀ : X₀, (M.initShared c₀).toReal * dpValueP1a M T 0 c₀ M.initLocal M.initLocal := by
  rw [initExpectedDPValue_def, initCommPMF_infoP1a]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  by_cases hc₀ : M.initShared c₀ = 0
  · simp [hc₀]
  · rw [initCoordBelief_infoP1a_eq M ((PMF.mem_support_iff _ _).mpr hc₀), dpValueP1a_def]

end FactoredDP_P1a

section FactoredDP_P1bP1c

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)
  [Fintype X₀] [Fintype X] [Fintype U]

/-- Factored coordinator dynamic-programming value function $V_t(x_0, \pi_1, \pi_2)$ under
`infoP1b`. -/
noncomputable def dpValueP1b (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t)) : ℝ :=
  dpValue M (infoP1b M) T t (factoredBeliefHist x₀ π₁ π₂)
lemma dpValueP1b_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t)) :
    dpValueP1b M T t x₀ π₁ π₂ = dpValue M (infoP1b M) T t (factoredBeliefHist x₀ π₁ π₂) := rfl

/-- Factored coordinator action-value function $Q_t(x_0, \pi_1, \pi_2, \gamma)$ under `infoP1b`. -/
noncomputable def dpQP1b (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) : ℝ :=
  dpQ M (infoP1b M) T t (factoredBeliefHist x₀ π₁ π₂) γ
lemma dpQP1b_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) :
    dpQP1b M T t x₀ π₁ π₂ γ = dpQ M (infoP1b M) T t (factoredBeliefHist x₀ π₁ π₂) γ := rfl

/-- Factored coordinator dynamic-programming value function $V_t(x_0, \pi_1, \pi_2)$ under
`infoP1c`. -/
noncomputable def dpValueP1c (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) : ℝ :=
  dpValue M (infoP1c M) T t (factoredBeliefLocal x₀ π₁ π₂)
lemma dpValueP1c_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1c M T t x₀ π₁ π₂ = dpValue M (infoP1c M) T t (factoredBeliefLocal x₀ π₁ π₂) := rfl

/-- Factored coordinator action-value function $Q_t(x_0, \pi_1, \pi_2, \gamma)$ under `infoP1c`. -/
noncomputable def dpQP1c (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X)
    (γ : Prescription (fun _ ↦ X) U t) : ℝ :=
  dpQ M (infoP1c M) T t (factoredBeliefLocal x₀ π₁ π₂) γ
lemma dpQP1c_def (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1c M T t x₀ π₁ π₂ γ = dpQ M (infoP1c M) T t (factoredBeliefLocal x₀ π₁ π₂) γ := rfl

@[simp, grind =]
lemma dpValueP1b_self (T : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X T)) :
    dpValueP1b M T T x₀ π₁ π₂ = 0 := dpValue_self M (infoP1b M) T _
@[simp, grind =]
lemma dpValueP1c_self (T : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) : dpValueP1c M T T x₀ π₁ π₂ = 0 :=
  dpValue_self M (infoP1c M) T _

theorem dpValueP1b_eq_sInf {T t : ℕ} (ht : t < T) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t)) :
    dpValueP1b M T t x₀ π₁ π₂ = sInf (Set.range (dpQP1b M T t x₀ π₁ π₂)) :=
  dpValue_eq_sInf M (infoP1b M) ht _
theorem dpValueP1c_eq_sInf {T t : ℕ} (ht : t < T) (x₀ : X₀) (π₁ π₂ : PMF X) :
    dpValueP1c M T t x₀ π₁ π₂ = sInf (Set.range (dpQP1c M T t x₀ π₁ π₂)) :=
  dpValue_eq_sInf M (infoP1c M) ht _

/-- Factored Bellman `Q`-expansion for `infoP1b`. -/
theorem dpQP1b_eq (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF (LocalHistory X t))
    (γ : Prescription (LocalHistory X) U t) :
    dpQP1b M T t x₀ π₁ π₂ γ =
      (∑ p₁ : LocalHistory X t, (π₁ p₁).toReal * ∑ p₂ : LocalHistory X t, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, currentLocal p₁, currentLocal p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U),
        (stepIncrPMF M (infoP1b M) t (factoredBeliefHist x₀ π₁ π₂) γ z).toReal *
          dpValueP1b M T (t + 1) z.1 (etaP1b₁ M t x₀ π₁ γ z) (etaP1b₂ M t x₀ π₂ γ z) := by
  rw [dpQP1b_def, dpQ_def, stepExpectedCost_factoredBeliefHist]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : stepIncrPMF M (infoP1b M) t (factoredBeliefHist x₀ π₁ π₂) γ z = 0
  · simp [hz]
  · rw [beliefUpdate_infoP1b_factored M t x₀ π₁ π₂ γ ((PMF.mem_support_iff _ _).mpr hz),
      dpValueP1b_def]

/-- Factored Bellman `Q`-expansion for `infoP1c`. -/
theorem dpQP1c_eq (T t : ℕ) (x₀ : X₀) (π₁ π₂ : PMF X) (γ : Prescription (fun _ ↦ X) U t) :
    dpQP1c M T t x₀ π₁ π₂ γ =
      (∑ p₁ : X, (π₁ p₁).toReal * ∑ p₂ : X, (π₂ p₂).toReal *
        ∑ u₁ : U, (γ p₁ u₁).toReal * ∑ u₂ : U, (γ p₂ u₂).toReal *
          M.stageCost t (x₀, p₁, p₂) (u₁, u₂)) +
      ∑ z : X₀ × (U × U),
        (stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z).toReal *
          dpValueP1c M T (t + 1) z.1 (etaP1c₁ M t x₀ π₁ γ z) (etaP1c₂ M t x₀ π₂ γ z) := by
  rw [dpQP1c_def, dpQ_def, stepExpectedCost_factoredBeliefLocal]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : stepIncrPMF M (infoP1c M) t (factoredBeliefLocal x₀ π₁ π₂) γ z = 0
  · simp [hz]
  · rw [beliefUpdate_infoP1c_factored M t x₀ π₁ π₂ γ ((PMF.mem_support_iff _ _).mpr hz),
      dpValueP1c_def]

/-- Initial expected DP value under `infoP1b` in terms of `dpValueP1b`. -/
theorem initExpectedDPValue_infoP1b_eq (T : ℕ) :
    initExpectedDPValue M (infoP1b M) T =
      ∑ c₀ : X₀, (M.initShared c₀).toReal * dpValueP1b M T 0 c₀ M.initLocal M.initLocal := by
  rw [initExpectedDPValue_def, initCommPMF_infoP1b]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  by_cases hc₀ : M.initShared c₀ = 0
  · simp [hc₀]
  · rw [initCoordBelief_infoP1b_eq M ((PMF.mem_support_iff _ _).mpr hc₀), dpValueP1b_def]

/-- Initial expected DP value under `infoP1c` in terms of `dpValueP1c`. -/
theorem initExpectedDPValue_infoP1c_eq (T : ℕ) :
    initExpectedDPValue M (infoP1c M) T =
      ∑ c₀ : X₀, (M.initShared c₀).toReal * dpValueP1c M T 0 c₀ M.initLocal M.initLocal := by
  rw [initExpectedDPValue_def, initCommPMF_infoP1c]
  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
  by_cases hc₀ : M.initShared c₀ = 0
  · simp [hc₀]
  · rw [initCoordBelief_infoP1c_eq M ((PMF.mem_support_iff _ _).mpr hc₀), dpValueP1c_def]

end FactoredDP_P1bP1c

/-! ### Projection from One-Step Delayed Sharing (`infoP1a`) to `infoP1c` -/

section LiftP1cToP1a

variable {X₀ X U : Type u} {W₀ W : Type*}

/-- Projects a one-step delayed sharing common history $(X^0_{1:t}, U_{1:t-1}, X^{1,2}_{1:t-1})$
in `infoP1a` to the action-shared common history $(X^0_{1:t}, U_{1:t-1})$ in `infoP1c`. -/
def forgetDelayedLocal :
    {t : ℕ} → HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t →
      HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t
  | 0, c => c
  | _ + 1, (c, (x₀', u, _)) => (forgetDelayedLocal c, (x₀', u))

@[simp, grind =]
lemma forgetDelayedLocal_zero (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) 0) :
    forgetDelayedLocal (t := 0) c = c := rfl

@[simp, grind =]
lemma forgetDelayedLocal_succ {t : ℕ}
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t) (z : X₀ × (U × U) × (X × X)) :
    forgetDelayedLocal (t := t + 1) (c, z) = (forgetDelayedLocal c, (z.1, z.2.1)) := rfl

@[simp, grind =]
lemma currentShared_forgetDelayedLocal {t : ℕ}
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t) :
    currentShared (forgetDelayedLocal c) = currentShared c := by
  cases t <;> rfl

/-- Embeds an `infoP1c` behavioral strategy into `infoP1a` by discarding delayed local-state
observations from the common history via `forgetDelayedLocal`. -/
def liftStrategyP1cToP1a {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T :=
  fun t p c ↦ h t p (forgetDelayedLocal c)

lemma liftStrategyP1cToP1a_def {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    liftStrategyP1cToP1a h = fun t p c ↦ h t p (forgetDelayedLocal c) := rfl

@[simp, grind =]
lemma liftStrategyP1cToP1a_apply {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) (p : X)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) t.val) :
    liftStrategyP1cToP1a h t p c = h t p (forgetDelayedLocal c) := rfl

/-- Projecting delayed local states out of `rollout` under lifted `infoP1c` strategies in `infoP1a`
recovers the `infoP1c` rollout identically on arbitrary discrete spaces. -/
theorem rollout_liftStrategyP1cToP1a_map (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : ℕ) (ht : t ≤ T) :
    (rollout M (infoP1a M) (liftStrategyP1cToP1a h₁) (liftStrategyP1cToP1a h₂) t ht).map
        (fun ⟨x, p, c⟩ ↦ (x, p, forgetDelayedLocal c)) =
      rollout M (infoP1c M) h₁ h₂ t ht := by
  induction t with
  | zero => simp [PMF.map_comp, Function.comp_def]
  | succ s ih =>
      rw [rollout_succ, rollout_succ, ← ih (Nat.le_of_succ_le ht), PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun ⟨x, p, c⟩ ↦ by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def])

/-- Stage state-action distribution under `liftStrategyP1cToP1a` in `infoP1a` equals that in
`infoP1c`. -/
@[simp, grind =]
theorem stageStateActionPMF_liftStrategyP1cToP1a_eq (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) :
    stageStateActionPMF M (infoP1a M) (liftStrategyP1cToP1a h₁) (liftStrategyP1cToP1a h₂) t =
      stageStateActionPMF M (infoP1c M) h₁ h₂ t := by
  rw [stageStateActionPMF_eq_rollout_bind, stageStateActionPMF_eq_rollout_bind,
    ← rollout_liftStrategyP1cToP1a_map M h₁ h₂ t.val (Nat.le_of_lt t.isLt), PMF.bind_map]
  rfl

/-- General discrete-space `ennrealExpectedCost` is preserved by `liftStrategyP1cToP1a`. -/
@[simp, grind =]
theorem ennrealExpectedCost_liftStrategyP1cToP1a_eq (M : DecentralizedTeam X₀ X U W₀ W) {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ennrealExpectedCost M (infoP1a M) (liftStrategyP1cToP1a h₁) (liftStrategyP1cToP1a h₂) =
      ennrealExpectedCost M (infoP1c M) h₁ h₂ := by
  simp [ennrealExpectedCost_def]

/-- Finite-space `expectedCost` is preserved by `liftStrategyP1cToP1a`. -/
@[simp, grind =]
theorem expectedCost_liftStrategyP1cToP1a_eq (M : DecentralizedTeam X₀ X U W₀ W)
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    expectedCost M (infoP1a M) (liftStrategyP1cToP1a h₁) (liftStrategyP1cToP1a h₂) =
      expectedCost M (infoP1c M) h₁ h₂ :=
  expectedCost_eq_of_stageStateActionPMF_eq M (infoP1a M) (infoP1c M)
    (liftStrategyP1cToP1a h₁) (liftStrategyP1cToP1a h₂) h₁ h₂
    (stageStateActionPMF_liftStrategyP1cToP1a_eq M h₁ h₂)

end LiftP1cToP1a

end Papers.arxiv_2307_07150
