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

public import Papers.arxiv_2307_07150.ConditionalIndependence

/-!
# Asymmetric Strategy Reduction (`infoP1b` to `infoP1c`)

This module formalizes under standard Lean axioms the conditional-probability reduction of full
local-history strategies (`infoP1b`) to current-local-state strategies (`infoP1c`) for arbitrary
asymmetric strategy pairs.

## Main declarations

- `Papers.arxiv_2307_07150.reducedStrategy₁`, `Papers.arxiv_2307_07150.reducedStrategy₂`,
  `Papers.arxiv_2307_07150.stageStateActionCommPMF`,
  `Papers.arxiv_2307_07150.reducedStrategy₁_apply`,
  `Papers.arxiv_2307_07150.reducedStrategy₂_apply`: conditional-probability reduced strategies
  $\bar{g}^1, \bar{g}^2$ in `infoP1c` induced by $(g_1, g_2)$ in `infoP1b`.
- `Papers.arxiv_2307_07150.stageStateActionCommPMF_reducedStrategy_eq`,
  `Papers.arxiv_2307_07150.stageStateActionPMF_reducedStrategy_eq`,
  `Papers.arxiv_2307_07150.ennrealExpectedCost_reducedStrategy_eq`,
  `Papers.arxiv_2307_07150.expectedCost_reducedStrategy_eq`: preservation of stage joint
  $(X_t, U_t, C_t)$ and $(X_t, U_t)$ distributions and finite/discrete expected costs under the
  conditional-probability reduction.
- `Papers.arxiv_2307_07150.liftStrategyP1cToP1b`,
  `Papers.arxiv_2307_07150.IsOptimalAsymmetric`,
  `Papers.arxiv_2307_07150.isOptimalAsymmetric_liftStrategyP1cToP1b_iff`,
  `Papers.arxiv_2307_07150.iInf_expectedCost_infoP1b_eq_infoP1c`: embedding of `infoP1c` into
  `infoP1b` and equivalence of asymmetric optimality between `infoP1b` and `infoP1c`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.07150v1`):

- Section IV, Equations (13)–(14) (`\eqref{eq:cond_prob1}`, `\eqref{eq:gbar}`, `main.tex:558-577`):
  `reducedStrategy₁`, `reducedStrategy₂`, `stageStateActionCommPMF`, `reducedStrategy₁_apply`,
  `reducedStrategy₂_apply`, `stageStateActionCommPMF_reducedStrategy_eq`,
  `stageStateActionPMF_reducedStrategy_eq`, `ennrealExpectedCost_reducedStrategy_eq`,
  `expectedCost_reducedStrategy_eq`, `liftStrategyP1cToP1b`, `IsOptimalAsymmetric`,
  `exists_strategyPair_expectedCost_eq_infoP1b_infoP1c`,
  `isOptimalAsymmetric_liftStrategyP1cToP1b_iff`, `iInf_expectedCost_infoP1b_eq_infoP1c`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u v

/-! ### Asymmetric Conditional-Probability Reduction Between `infoP1b` and `infoP1c` -/

section AsymmetricReduction

variable {X₀ U : Type u} {X W₀ W : Type*} (M : DecentralizedTeam X₀ X U W₀ W)

private lemma pmf_map_equiv_apply_asym {κ β δ : Type*} (μ : PMF δ) (e : κ × β ≃ δ)
    (g : δ → κ) (hg : ∀ kb : κ × β, g (e kb) = kb.1) (k₀ : κ) :
    (μ.map g) k₀ = ∑' b : β, μ (e (k₀, b)) := by
  classical
  rw [PMF.map_apply, ← Equiv.tsum_eq e]
  simp_rw [hg]
  rw [tsum_prod' (f := fun c : κ × β ↦ if k₀ = c.1 then μ (e c) else 0), tsum_eq_single k₀]
  · simp
  · intro k hk
    simp [hk.symm]

/-- Unnormalized stage-$t$ marginal action weight for agent $1$ at current local state $x$ and
common history $c$ in `infoP1b`. -/
noncomputable def actionWeight₁ {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₁ : U) : ℝ≥0∞ :=
  ∑' p₁ : LocalHistory X t.val,
    @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
      (weightP1b₁ M g₁ t.val (Nat.le_of_lt t.isLt) p₁ c * g₁ t p₁ c u₁) 0

/-- Unnormalized stage-$t$ marginal action weight for agent $2$ at current local state $x$ and
common history $c$ in `infoP1b`. -/
noncomputable def actionWeight₂ {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₂ : U) : ℝ≥0∞ :=
  ∑' p₂ : LocalHistory X t.val,
    @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
      (weightP1b₂ M g₂ t.val (Nat.le_of_lt t.isLt) p₂ c * g₂ t p₂ c u₂) 0

lemma actionWeight₁_eq {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₁ : U) :
    actionWeight₁ M g₁ t x c u₁ =
      ∑' p₁ : LocalHistory X t.val,
        @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
          (weightP1b₁ M g₁ t.val (Nat.le_of_lt t.isLt) p₁ c * g₁ t p₁ c u₁) 0 := rfl

lemma actionWeight₂_eq {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₂ : U) :
    actionWeight₂ M g₂ t x c u₂ =
      ∑' p₂ : LocalHistory X t.val,
        @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
          (weightP1b₂ M g₂ t.val (Nat.le_of_lt t.isLt) p₂ c * g₂ t p₂ c u₂) 0 := rfl

lemma tsum_actionWeight₁_eq {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    (∑' u₁ : U, actionWeight₁ M g₁ t x c u₁) =
      ∑' p₁ : LocalHistory X t.val,
        @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
          (weightP1b₁ M g₁ t.val (Nat.le_of_lt t.isLt) p₁ c) 0 := by
  classical
  simp_rw [actionWeight₁_eq]
  rw [tsum_comm]
  refine tsum_congr fun p₁ ↦ ?_
  by_cases hp : currentLocal p₁ = x
  · simp [hp, ENNReal.tsum_mul_left]
  · simp [hp]

lemma tsum_actionWeight₂_eq {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    (∑' u₂ : U, actionWeight₂ M g₂ t x c u₂) =
      ∑' p₂ : LocalHistory X t.val,
        @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
          (weightP1b₂ M g₂ t.val (Nat.le_of_lt t.isLt) p₂ c) 0 := by
  classical
  simp_rw [actionWeight₂_eq]
  rw [tsum_comm]
  refine tsum_congr fun p₂ ↦ ?_
  by_cases hp : currentLocal p₂ = x
  · simp [hp, ENNReal.tsum_mul_left]
  · simp [hp]

lemma tsum_actionWeight₁_ne_top {T : ℕ}
    (g₁ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    (∑' u₁ : U, actionWeight₁ M g₁ t x c u₁) ≠ ∞ := by
  classical
  rw [tsum_actionWeight₁_eq]
  refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
  refine (tsum_le_tsum fun p₁ ↦ ?_).trans
    (tsum_weightP1b₁_le_one M g₁ t.val (Nat.le_of_lt t.isLt) c)
  by_cases hp : currentLocal p₁ = x <;> simp [hp]

lemma tsum_actionWeight₂_ne_top {T : ℕ}
    (g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    (∑' u₂ : U, actionWeight₂ M g₂ t x c u₂) ≠ ∞ := by
  classical
  rw [tsum_actionWeight₂_eq]
  refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
  refine (tsum_le_tsum fun p₂ ↦ ?_).trans
    (tsum_weightP1b₂_le_one M g₂ t.val (Nat.le_of_lt t.isLt) c)
  by_cases hp : currentLocal p₂ = x <;> simp [hp]

/-- Reduced-information strategy $\bar{g}^1$ in `infoP1c` associated to a strategy pair $(g_1, g_2)$
in `infoP1b`, equal to the conditional action distribution
$\mathbb{P}^{(g_1, g_2)}(U^1_t = \cdot \mid X^1_t = x, C_t = c_t)$ whenever $(X^1_t = x, C_t = c_t)$
has positive probability (with fallback `g₁ t (constLocalHistory t.val x) c_t`). -/
noncomputable def reducedStrategy₁ {T : ℕ}
    (g₁ _g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  fun t x c ↦
    @dite (PMF U) ((∑' u₁ : U, actionWeight₁ M g₁ t x c u₁) ≠ 0) (Classical.propDecidable _)
      (fun hw ↦ PMF.normalize (actionWeight₁ M g₁ t x c) hw (tsum_actionWeight₁_ne_top M g₁ t x c))
      (fun _ ↦ g₁ t (constLocalHistory t.val x) c)

/-- Reduced-information strategy $\bar{g}^2$ in `infoP1c` associated to a strategy pair $(g_1, g_2)$
in `infoP1b`, equal to the conditional action distribution
$\mathbb{P}^{(g_1, g_2)}(U^2_t = \cdot \mid X^2_t = x, C_t = c_t)$ whenever $(X^2_t = x, C_t = c_t)$
has positive probability (with fallback `g₂ t (constLocalHistory t.val x) c_t`). -/
noncomputable def reducedStrategy₂ {T : ℕ}
    (_g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  fun t x c ↦
    @dite (PMF U) ((∑' u₂ : U, actionWeight₂ M g₂ t x c u₂) ≠ 0) (Classical.propDecidable _)
      (fun hw ↦ PMF.normalize (actionWeight₂ M g₂ t x c) hw (tsum_actionWeight₂_ne_top M g₂ t x c))
      (fun _ ↦ g₂ t (constLocalHistory t.val x) c)

lemma reducedStrategy₁_def {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    reducedStrategy₁ M g₁ g₂ = fun t x c ↦
      @dite (PMF U) ((∑' u₁ : U, actionWeight₁ M g₁ t x c u₁) ≠ 0) (Classical.propDecidable _)
        (fun hw ↦ PMF.normalize (actionWeight₁ M g₁ t x c) hw
          (tsum_actionWeight₁_ne_top M g₁ t x c))
        (fun _ ↦ g₁ t (constLocalHistory t.val x) c) := rfl

lemma reducedStrategy₂_def {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    reducedStrategy₂ M g₁ g₂ = fun t x c ↦
      @dite (PMF U) ((∑' u₂ : U, actionWeight₂ M g₂ t x c u₂) ≠ 0) (Classical.propDecidable _)
        (fun hw ↦ PMF.normalize (actionWeight₂ M g₂ t x c) hw
          (tsum_actionWeight₂_ne_top M g₂ t x c))
        (fun _ ↦ g₂ t (constLocalHistory t.val x) c) := rfl

lemma reducedStrategy₁_eq_normalize {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val)
    (hw : (∑' u₁ : U, actionWeight₁ M g₁ t x c u₁) ≠ 0) :
    reducedStrategy₁ M g₁ g₂ t x c =
      PMF.normalize (actionWeight₁ M g₁ t x c) hw (tsum_actionWeight₁_ne_top M g₁ t x c) := by
  rw [reducedStrategy₁, dite_eq_left (hc := hw)]

lemma reducedStrategy₂_eq_normalize {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val)
    (hw : (∑' u₂ : U, actionWeight₂ M g₂ t x c u₂) ≠ 0) :
    reducedStrategy₂ M g₁ g₂ t x c =
      PMF.normalize (actionWeight₂ M g₂ t x c) hw (tsum_actionWeight₂_ne_top M g₂ t x c) := by
  rw [reducedStrategy₂, dite_eq_left (hc := hw)]

private lemma reducedStrategy₁_mul_slice {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₁ : U) :
    (∑' p₁ : LocalHistory X t.val,
      @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
        (weightP1b₁ M g₁ t.val (Nat.le_of_lt t.isLt) p₁ c) 0) *
      reducedStrategy₁ M g₁ g₂ t x c u₁ =
      actionWeight₁ M g₁ t x c u₁ := by
  classical
  rw [← tsum_actionWeight₁_eq M g₁ t x c]
  by_cases hw : (∑' u : U, actionWeight₁ M g₁ t x c u) ≠ 0
  · have hnorm : reducedStrategy₁ M g₁ g₂ t x c =
        PMF.normalize (actionWeight₁ M g₁ t x c) hw (tsum_actionWeight₁_ne_top M g₁ t x c) := by
      rw [reducedStrategy₁, dite_eq_left (hc := hw)]
    rw [hnorm, PMF.normalize_apply]
    have htop := tsum_actionWeight₁_ne_top M g₁ t x c
    calc
      (∑' u : U, actionWeight₁ M g₁ t x c u) *
          (actionWeight₁ M g₁ t x c u₁ * (∑' u : U, actionWeight₁ M g₁ t x c u)⁻¹)
          = ((∑' u : U, actionWeight₁ M g₁ t x c u) *
              (∑' u : U, actionWeight₁ M g₁ t x c u)⁻¹) * actionWeight₁ M g₁ t x c u₁ := by
          ac_rfl
      _ = actionWeight₁ M g₁ t x c u₁ := by
          rw [ENNReal.mul_inv_cancel hw htop, one_mul]
  · push Not at hw
    have hau : actionWeight₁ M g₁ t x c u₁ = 0 :=
      (tsum_eq_zero_iff.mp hw) u₁
    rw [hw, hau, zero_mul]

private lemma reducedStrategy₂_mul_slice {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) (u₂ : U) :
    (∑' p₂ : LocalHistory X t.val,
      @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
        (weightP1b₂ M g₂ t.val (Nat.le_of_lt t.isLt) p₂ c) 0) *
      reducedStrategy₂ M g₁ g₂ t x c u₂ =
      actionWeight₂ M g₂ t x c u₂ := by
  classical
  rw [← tsum_actionWeight₂_eq M g₂ t x c]
  by_cases hw : (∑' u : U, actionWeight₂ M g₂ t x c u) ≠ 0
  · have hnorm : reducedStrategy₂ M g₁ g₂ t x c =
        PMF.normalize (actionWeight₂ M g₂ t x c) hw (tsum_actionWeight₂_ne_top M g₂ t x c) := by
      rw [reducedStrategy₂, dite_eq_left (hc := hw)]
    rw [hnorm, PMF.normalize_apply]
    have htop := tsum_actionWeight₂_ne_top M g₂ t x c
    calc
      (∑' u : U, actionWeight₂ M g₂ t x c u) *
          (actionWeight₂ M g₂ t x c u₂ * (∑' u : U, actionWeight₂ M g₂ t x c u)⁻¹)
          = ((∑' u : U, actionWeight₂ M g₂ t x c u) *
              (∑' u : U, actionWeight₂ M g₂ t x c u)⁻¹) * actionWeight₂ M g₂ t x c u₂ := by
          ac_rfl
      _ = actionWeight₂ M g₂ t x c u₂ := by
          rw [ENNReal.mul_inv_cancel hw htop, one_mul]
  · push Not at hw
    have hau : actionWeight₂ M g₂ t x c u₂ = 0 :=
      (tsum_eq_zero_iff.mp hw) u₂
    rw [hw, hau, zero_mul]

/-- Marginal identity linking `weightP1b₁` summed over local histories ending at `x` to `weightP1c₁`
of `reducedStrategy₁`. -/
lemma tsum_weightP1b₁_currentLocal_eq_weightP1c₁ {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₁ : LocalHistory X t,
        @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
          (weightP1b₁ M g₁ t ht p₁ c) 0) =
        weightP1c₁ M (reducedStrategy₁ M g₁ g₂) t ht x c
  | 0, _, x, _ => by
      classical
      rw [tsum_eq_single x] <;> simp +contextual [eq_comm]
  | s + 1, ht, x', (c, (x₀', u)) => by
      classical
      rw [tsum_prod' (f := fun p₁ : LocalHistory X s × X ↦
        @ite ℝ≥0∞ (currentLocal (t := s + 1) p₁ = x') (Classical.propDecidable _)
          (weightP1b₁ M g₁ (s + 1) ht p₁ (c, (x₀', u))) 0)]
      have hstep : ∀ p₁ : LocalHistory X s,
          (∑' y : X,
            @ite ℝ≥0∞ (currentLocal (t := s + 1) (p₁, y) = x') (Classical.propDecidable _)
              (weightP1b₁ M g₁ (s + 1) ht (p₁, y) (c, (x₀', u))) 0) =
            ∑' x₁ : X,
              (if currentLocal p₁ = x₁ then
                weightP1b₁ M g₁ s (Nat.le_of_succ_le ht) p₁ c * g₁ ⟨s, ht⟩ p₁ c u.1 else 0) *
                (M.distLocal.map (M.stepLocal s x₁ (currentShared c) u)) x' := fun p₁ ↦ by
        rw [tsum_eq_single x', tsum_eq_single (currentLocal p₁)] <;>
          simp +contextual [eq_comm]
      simp_rw [hstep]
      rw [tsum_comm, weightP1c₁_succ]
      refine tsum_congr fun x₁ ↦ ?_
      rw [ENNReal.tsum_mul_right]
      have h1 :
          (∑' p₁ : LocalHistory X s,
            if currentLocal p₁ = x₁ then
              weightP1b₁ M g₁ s (Nat.le_of_succ_le ht) p₁ c * g₁ ⟨s, ht⟩ p₁ c u.1
            else 0) =
            actionWeight₁ M g₁ ⟨s, ht⟩ x₁ c u.1 := rfl
      rw [h1, ← reducedStrategy₁_mul_slice M g₁ g₂ ⟨s, ht⟩ x₁ c u.1,
        tsum_weightP1b₁_currentLocal_eq_weightP1c₁ g₁ g₂ s (Nat.le_of_succ_le ht) x₁ c]

/-- Marginal identity linking `weightP1b₂` summed over local histories ending at `x` to `weightP1c₂`
of `reducedStrategy₂`. -/
lemma tsum_weightP1b₂_currentLocal_eq_weightP1c₂ {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₂ : LocalHistory X t,
        @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
          (weightP1b₂ M g₂ t ht p₂ c) 0) =
        weightP1c₂ M (reducedStrategy₂ M g₁ g₂) t ht x c
  | 0, _, x, _ => by
      classical
      rw [tsum_eq_single x] <;> simp +contextual [eq_comm]
  | s + 1, ht, x', (c, (x₀', u)) => by
      classical
      rw [tsum_prod' (f := fun p₂ : LocalHistory X s × X ↦
        @ite ℝ≥0∞ (currentLocal (t := s + 1) p₂ = x') (Classical.propDecidable _)
          (weightP1b₂ M g₂ (s + 1) ht p₂ (c, (x₀', u))) 0)]
      have hstep : ∀ p₂ : LocalHistory X s,
          (∑' y : X,
            @ite ℝ≥0∞ (currentLocal (t := s + 1) (p₂, y) = x') (Classical.propDecidable _)
              (weightP1b₂ M g₂ (s + 1) ht (p₂, y) (c, (x₀', u))) 0) =
            ∑' x₂ : X,
              (if currentLocal p₂ = x₂ then
                weightP1b₂ M g₂ s (Nat.le_of_succ_le ht) p₂ c * g₂ ⟨s, ht⟩ p₂ c u.2 else 0) *
                (M.distLocal.map (M.stepLocal s x₂ (currentShared c) u)) x' := fun p₂ ↦ by
        rw [tsum_eq_single x', tsum_eq_single (currentLocal p₂)] <;>
          simp +contextual [eq_comm]
      simp_rw [hstep]
      rw [tsum_comm, weightP1c₂_succ]
      refine tsum_congr fun x₂ ↦ ?_
      rw [ENNReal.tsum_mul_right]
      have h2 :
          (∑' p₂ : LocalHistory X s,
            if currentLocal p₂ = x₂ then
              weightP1b₂ M g₂ s (Nat.le_of_succ_le ht) p₂ c * g₂ ⟨s, ht⟩ p₂ c u.2
            else 0) =
            actionWeight₂ M g₂ ⟨s, ht⟩ x₂ c u.2 := rfl
      rw [h2, ← reducedStrategy₂_mul_slice M g₁ g₂ ⟨s, ht⟩ x₂ c u.2,
        tsum_weightP1b₂_currentLocal_eq_weightP1c₂ g₁ g₂ s (Nat.le_of_succ_le ht) x₂ c]

/-- Conditional-probability formula for `reducedStrategy₁`: whenever `(X¹_t = x, C_t = c)` has
positive probability under `stageFullPMF M (infoP1b M) g₁ g₂ t`, `reducedStrategy₁` equals the exact
conditional probability of `U¹_t = u₁` given `(X¹_t = x, C_t = c)`. -/
theorem reducedStrategy₁_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val)
    (hpos : ((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.1, q.2.2.1)) (x, c) ≠ 0)
    (u₁ : U) :
    reducedStrategy₁ M g₁ g₂ t x c u₁ =
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.1, q.1.2.1, q.2.2.1))
        (u₁, x, c)) /
        (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.1, q.2.2.1)) (x, c)) := by
  classical
  let ht := Nat.le_of_lt t.isLt
  let κ := sharedWeight M t.val c * (∑' p₂ : LocalHistory X t.val, weightP1b₂ M g₂ t.val ht p₂ c)
  have hnum : ∀ u : U,
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.1, q.1.2.1, q.2.2.1))
        (u, x, c)) = κ * actionWeight₁ M g₁ t x c u := by
    intro u
    have hmap := pmf_map_equiv_apply_asym (stageFullPMF M (infoP1b M) g₁ g₂ t)
      { toFun := fun q ↦ ((q.2.1, q.1.2.1, q.2.2.1), q.2.2.2.1, q.1.2.2, (q.1.1, q.2.2.2.2))
        invFun := fun q ↦ ((q.2.2.2.1, q.1.2.1, q.2.2.1), (q.1.1, q.1.2.2, q.2.1, q.2.2.2.2))
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _, _, ⟨_, _⟩⟩ ↦ rfl }
      (fun q ↦ (q.2.2.2.1, q.1.2.1, q.2.2.1))
      (fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl) (u, x, c)
    rw [hmap]
    change (∑' b : X₀ × X × (LocalHistory X t.val × LocalHistory X t.val) × U,
      stageFullPMF M (infoP1b M) g₁ g₂ t ((b.1, x, b.2.1), b.2.2.1, c, (u, b.2.2.2))) = _
    rw [tsum_prod' (f := fun r : X₀ × X × (LocalHistory X t.val × LocalHistory X t.val) × U ↦
      stageFullPMF M (infoP1b M) g₁ g₂ t ((r.1, x, r.2.1), r.2.2.1, c, (u, r.2.2.2)))]
    have hstep1 : ∀ x₀ : X₀,
        (∑' r : X × (LocalHistory X t.val × LocalHistory X t.val) × U,
          stageFullPMF M (infoP1b M) g₁ g₂ t ((x₀, x, r.1), r.2.1, c, (u, r.2.2))) =
          if x₀ = currentShared c then
            ∑' p₁ : LocalHistory X t.val, ∑' p₂ : LocalHistory X t.val, ∑' u₂ : U,
              (if currentLocal p₁ = x then
                sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                  weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u * g₂ t p₂ c u₂ else 0)
          else 0 := by
      intro x₀
      by_cases hx₀ : x₀ = currentShared c
      · subst hx₀
        rw [ite_eq_left (hc := rfl),
          tsum_prod' (f := fun r : X × (LocalHistory X t.val × LocalHistory X t.val) × U ↦
            stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x, r.1), r.2.1, c, (u, r.2.2)))]
        simp_rw [tsum_prod' (f := fun r : (LocalHistory X t.val × LocalHistory X t.val) × U ↦
          stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x, _), r.1, c, (u, r.2)))]
        simp_rw [tsum_prod' (f := fun r : LocalHistory X t.val × LocalHistory X t.val ↦
          ∑' u₂ : U, stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x, _), r, c, (u, u₂)))]
        rw [tsum_comm]
        refine tsum_congr fun p₁ ↦ ?_
        rw [tsum_comm]
        refine tsum_congr fun p₂ ↦ ?_
        rw [tsum_eq_single (currentLocal p₂)]
        · refine tsum_congr fun u₂ ↦ ?_
          simp only [stageFullPMF_apply, rollout_infoP1b_eq_mul]
          by_cases hp₁ : currentLocal p₁ = x
          · simp [hp₁]
          · have hne : (currentShared c, x, currentLocal p₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₁ (congrArg (fun q ↦ q.2.1) h).symm
            simp [hp₁, hne]
        · intro x₂ hx₂
          have hzero : ∀ u₂ : U,
              stageFullPMF M (infoP1b M) g₁ g₂ t
                ((currentShared c, x, x₂), (p₁, p₂), c, (u, u₂)) = 0 := fun u₂ ↦ by
            have hne : (currentShared c, x, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hx₂ (congrArg (fun q ↦ q.2.2) h)
            simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
          simp [hzero]
      · rw [ite_eq_right (hnc := hx₀)]
        refine tsum_eq_zero_iff.mpr fun ⟨r₁, ⟨p₁, p₂⟩, u₂⟩ ↦ ?_
        have hne : (x₀, x, r₁) ≠ (currentShared c, currentLocal p₁, currentLocal p₂) :=
          fun h ↦ hx₀ (congrArg Prod.fst h)
        simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
    simp_rw [hstep1]
    rw [tsum_eq_single (currentShared c)]
    · simp only [↓reduceIte]
      have hinner : ∀ p₁ : LocalHistory X t.val,
          (∑' p₂ : LocalHistory X t.val, ∑' u₂ : U,
            if currentLocal p₁ = x then
              sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u * g₂ t p₂ c u₂ else 0) =
            κ * (if currentLocal p₁ = x then weightP1b₁ M g₁ t.val ht p₁ c * g₁ t p₁ c u else 0) :=
        fun p₁ ↦ by
          by_cases hp₁ : currentLocal p₁ = x
          · simp only [hp₁, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
            calc
              ∑' p₂ : LocalHistory X t.val,
                  sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                    weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u
                  = ∑' p₂ : LocalHistory X t.val,
                      (sharedWeight M t.val c * (weightP1b₁ M g₁ t.val ht p₁ c * g₁ t p₁ c u)) *
                        weightP1b₂ M g₂ t.val ht p₂ c :=
                tsum_congr fun p₂ ↦ by ac_rfl
              _ = κ * (weightP1b₁ M g₁ t.val ht p₁ c * g₁ t p₁ c u) := by
                rw [ENNReal.tsum_mul_left]; dsimp [κ]; ac_rfl
          · simp [hp₁]
      simp_rw [hinner, ENNReal.tsum_mul_left]
      rfl
    · intro x₀ hx₀; simp [hx₀]
  have hden :
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.1, q.2.2.1)) (x, c)) =
        ∑' u : U,
          (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.1, q.1.2.1, q.2.2.1))
            (u, x, c)) := by
    have hcomp :
        ((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.1, q.2.2.1)) =
          (((stageFullPMF M (infoP1b M) g₁ g₂ t).map
            fun q ↦ (q.2.2.2.1, q.1.2.1, q.2.2.1)).map Prod.snd) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_snd_apply]
  have hden' : (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.1, q.2.2.1)) (x, c)) =
      κ * ∑' u : U, actionWeight₁ M g₁ t x c u := by
    rw [hden]; simp_rw [hnum, ENNReal.tsum_mul_left]
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul (hden' ▸ hpos)
  have hw0 : (∑' u : U, actionWeight₁ M g₁ t x c u) ≠ 0 := right_ne_zero_of_mul (hden' ▸ hpos)
  have hκtop : κ ≠ ∞ :=
    ENNReal.mul_ne_top (sharedWeight_ne_top M t.val c) (tsum_weightP1b₂_ne_top M g₂ t.val ht c)
  have hnorm : reducedStrategy₁ M g₁ g₂ t x c =
      PMF.normalize (actionWeight₁ M g₁ t x c) hw0 (tsum_actionWeight₁_ne_top M g₁ t x c) := by
    rw [reducedStrategy₁, dite_eq_left (hc := hw0)]
  rw [hnorm, PMF.normalize_apply, hnum u₁, hden', div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hκ0) (Or.inl hκtop)]
  calc
    actionWeight₁ M g₁ t x c u₁ * (∑' u : U, actionWeight₁ M g₁ t x c u)⁻¹
        = (κ * κ⁻¹) * (actionWeight₁ M g₁ t x c u₁ * (∑' u : U, actionWeight₁ M g₁ t x c u)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hκ0 hκtop, one_mul]
    _ = (κ * actionWeight₁ M g₁ t x c u₁) *
          (κ⁻¹ * (∑' u : U, actionWeight₁ M g₁ t x c u)⁻¹) := by ac_rfl

/-- Conditional-probability formula for `reducedStrategy₂`: whenever `(X²_t = x, C_t = c)` has
positive probability under `stageFullPMF M (infoP1b M) g₁ g₂ t`, `reducedStrategy₂` equals the exact
conditional probability of `U²_t = u₂` given `(X²_t = x, C_t = c)`. -/
theorem reducedStrategy₂_apply {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val)
    (hpos : ((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.2, q.2.2.1)) (x, c) ≠ 0)
    (u₂ : U) :
    reducedStrategy₂ M g₁ g₂ t x c u₂ =
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.2, q.1.2.2, q.2.2.1))
        (u₂, x, c)) /
        (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.2, q.2.2.1)) (x, c)) := by
  classical
  let ht := Nat.le_of_lt t.isLt
  let κ := sharedWeight M t.val c * (∑' p₁ : LocalHistory X t.val, weightP1b₁ M g₁ t.val ht p₁ c)
  have hnum : ∀ u : U,
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.2, q.1.2.2, q.2.2.1))
        (u, x, c)) = κ * actionWeight₂ M g₂ t x c u := by
    intro u
    have hmap := pmf_map_equiv_apply_asym (stageFullPMF M (infoP1b M) g₁ g₂ t)
      { toFun := fun q ↦ ((q.2.1, q.2.2.1, q.1.2.1), q.2.2.2.1, q.1.2.2, (q.2.2.2.2, q.1.1))
        invFun := fun q ↦ ((q.2.2.2.2, q.1.2.2, q.2.2.1), (q.1.1, q.1.2.1, q.2.1, q.2.2.2.1))
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _, _, ⟨_, _⟩⟩ ↦ rfl }
      (fun q ↦ (q.2.2.2.2, q.1.2.2, q.2.2.1))
      (fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl) (u, x, c)
    rw [hmap]
    change (∑' b : X₀ × X × (LocalHistory X t.val × LocalHistory X t.val) × U,
      stageFullPMF M (infoP1b M) g₁ g₂ t ((b.1, b.2.1, x), b.2.2.1, c, (b.2.2.2, u))) = _
    rw [tsum_prod' (f := fun r : X₀ × X × (LocalHistory X t.val × LocalHistory X t.val) × U ↦
      stageFullPMF M (infoP1b M) g₁ g₂ t ((r.1, r.2.1, x), r.2.2.1, c, (r.2.2.2, u)))]
    have hstep1 : ∀ x₀ : X₀,
        (∑' r : X × (LocalHistory X t.val × LocalHistory X t.val) × U,
          stageFullPMF M (infoP1b M) g₁ g₂ t ((x₀, r.1, x), r.2.1, c, (r.2.2, u))) =
          if x₀ = currentShared c then
            ∑' p₂ : LocalHistory X t.val, ∑' p₁ : LocalHistory X t.val, ∑' u₁ : U,
              (if currentLocal p₂ = x then
                sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                  weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u₁ * g₂ t p₂ c u else 0)
          else 0 := by
      intro x₀
      by_cases hx₀ : x₀ = currentShared c
      · subst hx₀
        rw [ite_eq_left (hc := rfl),
          tsum_prod' (f := fun r : X × (LocalHistory X t.val × LocalHistory X t.val) × U ↦
            stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, r.1, x), r.2.1, c, (r.2.2, u)))]
        simp_rw [tsum_prod' (f := fun r : (LocalHistory X t.val × LocalHistory X t.val) × U ↦
          stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, _, x), r.1, c, (r.2, u)))]
        simp_rw [tsum_prod' (f := fun r : LocalHistory X t.val × LocalHistory X t.val ↦
          ∑' u₁ : U, stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, _, x), r, c, (u₁, u)))]
        rw [tsum_comm]
        simp_rw [tsum_comm (f := fun x₁ p₂ ↦ ∑' u₁,
          stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x₁, x), (_, p₂), c, (u₁, u)))]
        rw [tsum_comm]
        refine tsum_congr fun p₂ ↦ tsum_congr fun p₁ ↦ ?_
        rw [tsum_eq_single (currentLocal p₁)]
        · refine tsum_congr fun u₁ ↦ ?_
          simp only [stageFullPMF_apply, rollout_infoP1b_eq_mul]
          by_cases hp₂ : currentLocal p₂ = x
          · simp [hp₂]
          · have hne : (currentShared c, currentLocal p₁, x) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₂ (congrArg (fun q ↦ q.2.2) h).symm
            simp [hp₂, hne]
        · intro x₁ hx₁
          have hzero : ∀ u₁ : U,
              stageFullPMF M (infoP1b M) g₁ g₂ t
                ((currentShared c, x₁, x), (p₁, p₂), c, (u₁, u)) = 0 := fun u₁ ↦ by
            have hne : (currentShared c, x₁, x) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hx₁ (congrArg (fun q ↦ q.2.1) h)
            simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
          simp [hzero]
      · rw [ite_eq_right (hnc := hx₀)]
        refine tsum_eq_zero_iff.mpr fun ⟨r₁, ⟨p₁, p₂⟩, u₁⟩ ↦ ?_
        have hne : (x₀, r₁, x) ≠ (currentShared c, currentLocal p₁, currentLocal p₂) :=
          fun h ↦ hx₀ (congrArg Prod.fst h)
        simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
    simp_rw [hstep1]
    rw [tsum_eq_single (currentShared c)]
    · simp only [↓reduceIte]
      have hinner : ∀ p₂ : LocalHistory X t.val,
          (∑' p₁ : LocalHistory X t.val, ∑' u₁ : U,
            if currentLocal p₂ = x then
              sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u₁ * g₂ t p₂ c u else 0) =
            κ * (if currentLocal p₂ = x then weightP1b₂ M g₂ t.val ht p₂ c * g₂ t p₂ c u else 0) :=
        fun p₂ ↦ by
          by_cases hp₂ : currentLocal p₂ = x
          · simp only [hp₂, ↓reduceIte]
            have hu₁ : ∀ p₁ : LocalHistory X t.val,
                (∑' u₁ : U,
                  sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                    weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u₁ * g₂ t p₂ c u) =
                  (sharedWeight M t.val c * (weightP1b₂ M g₂ t.val ht p₂ c * g₂ t p₂ c u)) *
                    weightP1b₁ M g₁ t.val ht p₁ c := fun p₁ ↦ by
              calc
                (∑' u₁ : U,
                    sharedWeight M t.val c * weightP1b₁ M g₁ t.val ht p₁ c *
                      weightP1b₂ M g₂ t.val ht p₂ c * g₁ t p₁ c u₁ * g₂ t p₂ c u)
                    = ∑' u₁ : U,
                        ((sharedWeight M t.val c * (weightP1b₂ M g₂ t.val ht p₂ c * g₂ t p₂ c u)) *
                          weightP1b₁ M g₁ t.val ht p₁ c) * g₁ t p₁ c u₁ :=
                  tsum_congr fun u₁ ↦ by ac_rfl
                _ = (sharedWeight M t.val c * (weightP1b₂ M g₂ t.val ht p₂ c * g₂ t p₂ c u)) *
                      weightP1b₁ M g₁ t.val ht p₁ c := by
                  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
            simp_rw [hu₁, ENNReal.tsum_mul_left]
            dsimp [κ]; ac_rfl
          · simp [hp₂]
      simp_rw [hinner, ENNReal.tsum_mul_left]
      rfl
    · intro x₀ hx₀; simp [hx₀]
  have hden :
      (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.2, q.2.2.1)) (x, c)) =
        ∑' u : U,
          (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.2.2.2.2, q.1.2.2, q.2.2.1))
            (u, x, c)) := by
    have hcomp :
        ((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.2, q.2.2.1)) =
          (((stageFullPMF M (infoP1b M) g₁ g₂ t).map
            fun q ↦ (q.2.2.2.2, q.1.2.2, q.2.2.1)).map Prod.snd) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_snd_apply]
  have hden' : (((stageFullPMF M (infoP1b M) g₁ g₂ t).map fun q ↦ (q.1.2.2, q.2.2.1)) (x, c)) =
      κ * ∑' u : U, actionWeight₂ M g₂ t x c u := by
    rw [hden]; simp_rw [hnum, ENNReal.tsum_mul_left]
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul (hden' ▸ hpos)
  have hw0 : (∑' u : U, actionWeight₂ M g₂ t x c u) ≠ 0 := right_ne_zero_of_mul (hden' ▸ hpos)
  have hκtop : κ ≠ ∞ :=
    ENNReal.mul_ne_top (sharedWeight_ne_top M t.val c) (tsum_weightP1b₁_ne_top M g₁ t.val ht c)
  have hnorm : reducedStrategy₂ M g₁ g₂ t x c =
      PMF.normalize (actionWeight₂ M g₂ t x c) hw0 (tsum_actionWeight₂_ne_top M g₂ t x c) := by
    rw [reducedStrategy₂, dite_eq_left (hc := hw0)]
  rw [hnorm, PMF.normalize_apply, hnum u₂, hden', div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hκ0) (Or.inl hκtop)]
  calc
    actionWeight₂ M g₂ t x c u₂ * (∑' u : U, actionWeight₂ M g₂ t x c u)⁻¹
        = (κ * κ⁻¹) * (actionWeight₂ M g₂ t x c u₂ * (∑' u : U, actionWeight₂ M g₂ t x c u)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hκ0 hκtop, one_mul]
    _ = (κ * actionWeight₂ M g₂ t x c u₂) *
          (κ⁻¹ * (∑' u : U, actionWeight₂ M g₂ t x c u)⁻¹) := by ac_rfl

/-- Joint distribution of $(X_t, U_t, C_t)$ at stage $t \in \mathrm{Fin}\,T$ under strategy pair
$(g_1, g_2)$ in an arbitrary information structure `I`. -/
noncomputable def stageStateActionCommPMF {Priv : ℕ → Type*} {InitComm : Type v}
    {Incr : ℕ → Type v} (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T) :
    PMF ((X₀ × X × X) × (U × U) × HistoryPrefix InitComm Incr t.val) :=
  (stageFullPMF M I g₁ g₂ t).map fun ⟨x, _, c, u⟩ ↦ (x, u, c)

lemma stageStateActionCommPMF_def {Priv : ℕ → Type*} {InitComm : Type v}
    {Incr : ℕ → Type v} (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T) :
    stageStateActionCommPMF M I g₁ g₂ t =
      (stageFullPMF M I g₁ g₂ t).map fun ⟨x, _, c, u⟩ ↦ (x, u, c) := rfl

lemma stageStateActionCommPMF_apply {Priv : ℕ → Type*} {InitComm : Type v}
    {Incr : ℕ → Type v} (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T)
    (xuc : (X₀ × X × X) × (U × U) × HistoryPrefix InitComm Incr t.val) :
    stageStateActionCommPMF M I g₁ g₂ t xuc =
      ∑' p : Priv t.val × Priv t.val,
        stageFullPMF M I g₁ g₂ t (xuc.1, p, xuc.2.2, xuc.2.1) :=
  pmf_map_equiv_apply_asym (stageFullPMF M I g₁ g₂ t)
    { toFun := fun q ↦ (q.1.1, q.2, q.1.2.2, q.1.2.1)
      invFun := fun q ↦ ((q.1, q.2.2.2, q.2.2.1), q.2.1)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (fun ⟨x, _, c, u⟩ ↦ (x, u, c)) (fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl) xuc

lemma stageStateActionPMF_eq_map_stageStateActionCommPMF {Priv : ℕ → Type*}
    {InitComm : Type v} {Incr : ℕ → Type v}
    (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) (t : Fin T) :
    stageStateActionPMF M I g₁ g₂ t =
      (stageStateActionCommPMF M I g₁ g₂ t).map fun ⟨x, u, _⟩ ↦ (x, u) := by
  rw [stageStateActionPMF_def, stageStateActionCommPMF_def, PMF.map_comp]
  rfl

/-- Law preservation for $(X_t, U_t, C_t)$: at every stage $t \in \mathrm{Fin}\,T$ (without any
finiteness assumption), the joint distribution of $(X_t, U_t, C_t)$ under
`(reducedStrategy₁ M g₁ g₂, reducedStrategy₂ M g₁ g₂)` in `infoP1c` equals that under `(g₁, g₂)` in
`infoP1b`. -/
theorem stageStateActionCommPMF_reducedStrategy_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) :
    stageStateActionCommPMF M (infoP1c M)
      (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) t =
      stageStateActionCommPMF M (infoP1b M) g₁ g₂ t := by
  classical
  let ht := Nat.le_of_lt t.isLt
  ext ⟨⟨x₀, x₁, x₂⟩, ⟨u₁, u₂⟩, c⟩
  rw [stageStateActionCommPMF_apply, stageStateActionCommPMF_apply]
  by_cases hx₀ : x₀ = currentShared c
  · subst hx₀
    have hP1c :
        (∑' p : X × X,
          stageFullPMF M (infoP1c M) (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) t
            ((currentShared c, x₁, x₂), p, c, (u₁, u₂))) =
          sharedWeight M t.val c *
            (weightP1c₁ M (reducedStrategy₁ M g₁ g₂) t.val ht x₁ c *
              reducedStrategy₁ M g₁ g₂ t x₁ c u₁) *
            (weightP1c₂ M (reducedStrategy₂ M g₁ g₂) t.val ht x₂ c *
              reducedStrategy₂ M g₁ g₂ t x₂ c u₂) := by
      rw [tsum_eq_single (x₁, x₂)]
      · simp only [stageFullPMF_apply, rollout_infoP1c_eq_mul, ↓reduceIte, one_mul]
        ac_rfl
      · rintro ⟨r₁, r₂⟩ hr
        have hne : (currentShared c, x₁, x₂) ≠ (currentShared c, r₁, r₂) := by
          rintro ⟨_, rfl, rfl⟩; exact hr rfl
        simp [stageFullPMF_apply, rollout_infoP1c_eq_mul, hne]
    have hP1b :
        (∑' p : LocalHistory X t.val × LocalHistory X t.val,
          stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x₁, x₂), p, c, (u₁, u₂))) =
          sharedWeight M t.val c * actionWeight₁ M g₁ t x₁ c u₁ *
            actionWeight₂ M g₂ t x₂ c u₂ := by
      rw [tsum_prod' (f := fun p : LocalHistory X t.val × LocalHistory X t.val ↦
        stageFullPMF M (infoP1b M) g₁ g₂ t ((currentShared c, x₁, x₂), p, c, (u₁, u₂)))]
      have hsplit : ∀ (p₁ p₂ : LocalHistory X t.val),
          stageFullPMF M (infoP1b M) g₁ g₂ t
            ((currentShared c, x₁, x₂), (p₁, p₂), c, (u₁, u₂)) =
            sharedWeight M t.val c *
              (if currentLocal p₁ = x₁ then weightP1b₁ M g₁ t.val ht p₁ c * g₁ t p₁ c u₁ else 0) *
              (if currentLocal p₂ = x₂ then weightP1b₂ M g₂ t.val ht p₂ c * g₂ t p₂ c u₂ else 0) :=
        fun p₁ p₂ ↦ by
          simp only [stageFullPMF_apply, rollout_infoP1b_eq_mul]
          by_cases hp₁ : currentLocal p₁ = x₁ <;> by_cases hp₂ : currentLocal p₂ = x₂
          · simp only [hp₁, hp₂, ↓reduceIte, one_mul]; ac_rfl
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₂ (congrArg (fun q ↦ q.2.2) h).symm
            simp [hp₂, hne]
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₁ (congrArg (fun q ↦ q.2.1) h).symm
            simp [hp₁, hne]
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₁ (congrArg (fun q ↦ q.2.1) h).symm
            simp [hp₁, hp₂, hne]
      simp_rw [hsplit, ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      simp_rw [ENNReal.tsum_mul_left]
      rw [actionWeight₁_eq, actionWeight₂_eq]
    rw [hP1c, hP1b,
      ← tsum_weightP1b₁_currentLocal_eq_weightP1c₁ M g₁ g₂ t.val ht x₁ c,
      ← tsum_weightP1b₂_currentLocal_eq_weightP1c₂ M g₁ g₂ t.val ht x₂ c,
      reducedStrategy₁_mul_slice M g₁ g₂ t x₁ c u₁,
      reducedStrategy₂_mul_slice M g₁ g₂ t x₂ c u₂]
  · have h0c : ∀ p : X × X,
        stageFullPMF M (infoP1c M) (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) t
          ((x₀, x₁, x₂), p, c, (u₁, u₂)) = 0 := fun ⟨p₁, p₂⟩ ↦ by
      have hne : (x₀, x₁, x₂) ≠ (currentShared c, p₁, p₂) :=
        fun h ↦ hx₀ (congrArg Prod.fst h)
      simp [stageFullPMF_apply, rollout_infoP1c_eq_mul, hne]
    have h0b : ∀ p : LocalHistory X t.val × LocalHistory X t.val,
        stageFullPMF M (infoP1b M) g₁ g₂ t ((x₀, x₁, x₂), p, c, (u₁, u₂)) = 0 := fun ⟨p₁, p₂⟩ ↦ by
      have hne : (x₀, x₁, x₂) ≠ (currentShared c, currentLocal p₁, currentLocal p₂) :=
        fun h ↦ hx₀ (congrArg Prod.fst h)
      simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
    simp [h0c, h0b]

/-- At every stage $t \in \mathrm{Fin}\,T$ (without finiteness assumptions), the joint state-action
distribution $(X_t, U_t)$ under `(reducedStrategy₁ M g₁ g₂, reducedStrategy₂ M g₁ g₂)` in `infoP1c`
equals that under `(g₁, g₂)` in `infoP1b`. -/
theorem stageStateActionPMF_reducedStrategy_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) :
    stageStateActionPMF M (infoP1c M)
      (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) t =
      stageStateActionPMF M (infoP1b M) g₁ g₂ t := by
  rw [stageStateActionPMF_eq_map_stageStateActionCommPMF,
    stageStateActionPMF_eq_map_stageStateActionCommPMF,
    stageStateActionCommPMF_reducedStrategy_eq]

/-- On general discrete spaces, `ennrealExpectedCost` under the reduced strategy pair in `infoP1c`
equals `ennrealExpectedCost` under `(g₁, g₂)` in `infoP1b`. -/
theorem ennrealExpectedCost_reducedStrategy_eq {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ennrealExpectedCost M (infoP1c M)
      (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) =
      ennrealExpectedCost M (infoP1b M) g₁ g₂ := by
  simp only [ennrealExpectedCost_def, stageStateActionPMF_reducedStrategy_eq]

/-- On finite state and action spaces, the finite-horizon expected cost $J(\bar{g}^1, \bar{g}^2)$ in
`infoP1c` equals $J(g_1, g_2)$ in `infoP1b`. -/
theorem expectedCost_reducedStrategy_eq [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    expectedCost M (infoP1c M)
      (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) =
      expectedCost M (infoP1b M) g₁ g₂ :=
  expectedCost_eq_of_stageStateActionPMF_eq M (infoP1c M) (infoP1b M)
    (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂) g₁ g₂
    (stageStateActionPMF_reducedStrategy_eq M g₁ g₂)

/-- Lifts a current-local-state strategy in `infoP1c` to a local-history strategy in `infoP1b` by
composing with `currentLocal`. -/
def liftStrategyP1cToP1b {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T :=
  fun t p c ↦ h t (currentLocal p) c

lemma liftStrategyP1cToP1b_def {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    liftStrategyP1cToP1b h = fun t p c ↦ h t (currentLocal p) c := rfl

@[simp, grind =]
lemma liftStrategyP1cToP1b_apply {T : ℕ}
    (h : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T)
    (t : Fin T) (p : LocalHistory X t.val)
    (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t.val) :
    liftStrategyP1cToP1b h t p c = h t (currentLocal p) c := rfl

private lemma tsum_weightP1b₁_lift_eq_weightP1c₁ {T : ℕ}
    (h₁ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₁ : LocalHistory X t,
        @ite ℝ≥0∞ (currentLocal p₁ = x) (Classical.propDecidable _)
          (weightP1b₁ M (liftStrategyP1cToP1b h₁) t ht p₁ c) 0) =
        weightP1c₁ M h₁ t ht x c
  | 0, _, x, _ => by
      classical
      rw [tsum_eq_single x] <;> simp +contextual [eq_comm]
  | s + 1, ht, x', (c, (x₀', u)) => by
      classical
      rw [tsum_prod' (f := fun p₁ : LocalHistory X s × X ↦
        @ite ℝ≥0∞ (currentLocal (t := s + 1) p₁ = x') (Classical.propDecidable _)
          (weightP1b₁ M (liftStrategyP1cToP1b h₁) (s + 1) ht p₁ (c, (x₀', u))) 0)]
      have hstep : ∀ p₁ : LocalHistory X s,
          (∑' y : X,
            @ite ℝ≥0∞ (currentLocal (t := s + 1) (p₁, y) = x') (Classical.propDecidable _)
              (weightP1b₁ M (liftStrategyP1cToP1b h₁) (s + 1) ht (p₁, y) (c, (x₀', u))) 0) =
            ∑' x₁ : X,
              (if currentLocal p₁ = x₁ then
                weightP1b₁ M (liftStrategyP1cToP1b h₁) s (Nat.le_of_succ_le ht) p₁ c else 0) *
                h₁ ⟨s, ht⟩ x₁ c u.1 *
                (M.distLocal.map (M.stepLocal s x₁ (currentShared c) u)) x' := fun p₁ ↦ by
        rw [tsum_eq_single x', tsum_eq_single (currentLocal p₁)] <;>
          simp +contextual [eq_comm]
      simp_rw [hstep]
      rw [tsum_comm, weightP1c₁_succ]
      refine tsum_congr fun x₁ ↦ ?_
      simp_rw [mul_assoc, ENNReal.tsum_mul_right]
      congr 1
      exact tsum_weightP1b₁_lift_eq_weightP1c₁ h₁ s (Nat.le_of_succ_le ht) x₁ c

private lemma tsum_weightP1b₂_lift_eq_weightP1c₂ {T : ℕ}
    (h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    ∀ (t : ℕ) (ht : t ≤ T) (x : X) (c : HistoryPrefix X₀ (fun _ ↦ X₀ × (U × U)) t),
      (∑' p₂ : LocalHistory X t,
        @ite ℝ≥0∞ (currentLocal p₂ = x) (Classical.propDecidable _)
          (weightP1b₂ M (liftStrategyP1cToP1b h₂) t ht p₂ c) 0) =
        weightP1c₂ M h₂ t ht x c
  | 0, _, x, _ => by
      classical
      rw [tsum_eq_single x] <;> simp +contextual [eq_comm]
  | s + 1, ht, x', (c, (x₀', u)) => by
      classical
      rw [tsum_prod' (f := fun p₂ : LocalHistory X s × X ↦
        @ite ℝ≥0∞ (currentLocal (t := s + 1) p₂ = x') (Classical.propDecidable _)
          (weightP1b₂ M (liftStrategyP1cToP1b h₂) (s + 1) ht p₂ (c, (x₀', u))) 0)]
      have hstep : ∀ p₂ : LocalHistory X s,
          (∑' y : X,
            @ite ℝ≥0∞ (currentLocal (t := s + 1) (p₂, y) = x') (Classical.propDecidable _)
              (weightP1b₂ M (liftStrategyP1cToP1b h₂) (s + 1) ht (p₂, y) (c, (x₀', u))) 0) =
            ∑' x₂ : X,
              (if currentLocal p₂ = x₂ then
                weightP1b₂ M (liftStrategyP1cToP1b h₂) s (Nat.le_of_succ_le ht) p₂ c else 0) *
                h₂ ⟨s, ht⟩ x₂ c u.2 *
                (M.distLocal.map (M.stepLocal s x₂ (currentShared c) u)) x' := fun p₂ ↦ by
        rw [tsum_eq_single x', tsum_eq_single (currentLocal p₂)] <;>
          simp +contextual [eq_comm]
      simp_rw [hstep]
      rw [tsum_comm, weightP1c₂_succ]
      refine tsum_congr fun x₂ ↦ ?_
      simp_rw [mul_assoc, ENNReal.tsum_mul_right]
      congr 1
      exact tsum_weightP1b₂_lift_eq_weightP1c₂ h₂ s (Nat.le_of_succ_le ht) x₂ c

/-- Lifting any strategy pair $(h_1, h_2)$ from `infoP1c` to `infoP1b` preserves the joint
$(X_t, U_t, C_t)$ distribution at every stage $t \in \mathrm{Fin}\,T$. -/
theorem stageStateActionCommPMF_liftStrategyP1cToP1b_eq {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) :
    stageStateActionCommPMF M (infoP1b M)
      (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t =
      stageStateActionCommPMF M (infoP1c M) h₁ h₂ t := by
  classical
  let ht := Nat.le_of_lt t.isLt
  ext ⟨⟨x₀, x₁, x₂⟩, ⟨u₁, u₂⟩, c⟩
  rw [stageStateActionCommPMF_apply, stageStateActionCommPMF_apply]
  by_cases hx₀ : x₀ = currentShared c
  · subst hx₀
    have hP1b :
        (∑' p : LocalHistory X t.val × LocalHistory X t.val,
          stageFullPMF M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t
            ((currentShared c, x₁, x₂), p, c, (u₁, u₂))) =
          sharedWeight M t.val c *
            ((∑' p₁ : LocalHistory X t.val,
              if currentLocal p₁ = x₁ then
                weightP1b₁ M (liftStrategyP1cToP1b h₁) t.val ht p₁ c else 0) *
              h₁ t x₁ c u₁) *
            ((∑' p₂ : LocalHistory X t.val,
              if currentLocal p₂ = x₂ then
                weightP1b₂ M (liftStrategyP1cToP1b h₂) t.val ht p₂ c else 0) *
              h₂ t x₂ c u₂) := by
      rw [tsum_prod' (f := fun p : LocalHistory X t.val × LocalHistory X t.val ↦
        stageFullPMF M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t
          ((currentShared c, x₁, x₂), p, c, (u₁, u₂)))]
      have hsplit : ∀ (p₁ p₂ : LocalHistory X t.val),
          stageFullPMF M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t
            ((currentShared c, x₁, x₂), (p₁, p₂), c, (u₁, u₂)) =
            sharedWeight M t.val c *
              ((if currentLocal p₁ = x₁ then
                weightP1b₁ M (liftStrategyP1cToP1b h₁) t.val ht p₁ c else 0) * h₁ t x₁ c u₁) *
              ((if currentLocal p₂ = x₂ then
                weightP1b₂ M (liftStrategyP1cToP1b h₂) t.val ht p₂ c else 0) * h₂ t x₂ c u₂) :=
        fun p₁ p₂ ↦ by
          simp only [stageFullPMF_apply, rollout_infoP1b_eq_mul, liftStrategyP1cToP1b_apply]
          by_cases hp₁ : currentLocal p₁ = x₁ <;> by_cases hp₂ : currentLocal p₂ = x₂
          · simp only [hp₁, hp₂, ↓reduceIte, one_mul]
            ac_rfl
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₂ (congrArg (fun q ↦ q.2.2) h).symm
            simp [hp₂, hne]
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₁ (congrArg (fun q ↦ q.2.1) h).symm
            simp [hp₁, hne]
          · have hne : (currentShared c, x₁, x₂) ≠
                (currentShared c, currentLocal p₁, currentLocal p₂) :=
              fun h ↦ hp₁ (congrArg (fun q ↦ q.2.1) h).symm
            simp [hp₁, hp₂, hne]
      simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc,
        ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      ac_rfl
    have hP1c :
        (∑' p : X × X,
          stageFullPMF M (infoP1c M) h₁ h₂ t ((currentShared c, x₁, x₂), p, c, (u₁, u₂))) =
          sharedWeight M t.val c *
            (weightP1c₁ M h₁ t.val ht x₁ c * h₁ t x₁ c u₁) *
            (weightP1c₂ M h₂ t.val ht x₂ c * h₂ t x₂ c u₂) := by
      rw [tsum_eq_single (x₁, x₂)]
      · simp only [stageFullPMF_apply, rollout_infoP1c_eq_mul, ↓reduceIte, one_mul]
        ac_rfl
      · rintro ⟨r₁, r₂⟩ hr
        have hne : (currentShared c, x₁, x₂) ≠ (currentShared c, r₁, r₂) := by
          rintro ⟨_, rfl, rfl⟩; exact hr rfl
        simp [stageFullPMF_apply, rollout_infoP1c_eq_mul, hne]
    rw [hP1b, hP1c, tsum_weightP1b₁_lift_eq_weightP1c₁, tsum_weightP1b₂_lift_eq_weightP1c₂]
  · have h0b : ∀ p : LocalHistory X t.val × LocalHistory X t.val,
        stageFullPMF M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t
          ((x₀, x₁, x₂), p, c, (u₁, u₂)) = 0 := fun ⟨p₁, p₂⟩ ↦ by
      have hne : (x₀, x₁, x₂) ≠ (currentShared c, currentLocal p₁, currentLocal p₂) :=
        fun h ↦ hx₀ (congrArg Prod.fst h)
      simp [stageFullPMF_apply, rollout_infoP1b_eq_mul, hne]
    have h0c : ∀ p : X × X,
        stageFullPMF M (infoP1c M) h₁ h₂ t ((x₀, x₁, x₂), p, c, (u₁, u₂)) = 0 := fun ⟨p₁, p₂⟩ ↦ by
      have hne : (x₀, x₁, x₂) ≠ (currentShared c, p₁, p₂) :=
        fun h ↦ hx₀ (congrArg Prod.fst h)
      simp [stageFullPMF_apply, rollout_infoP1c_eq_mul, hne]
    simp [h0b, h0c]

theorem stageStateActionPMF_liftStrategyP1cToP1b_eq {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) (t : Fin T) :
    stageStateActionPMF M (infoP1b M)
      (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) t =
      stageStateActionPMF M (infoP1c M) h₁ h₂ t := by
  rw [stageStateActionPMF_eq_map_stageStateActionCommPMF,
    stageStateActionPMF_eq_map_stageStateActionCommPMF,
    stageStateActionCommPMF_liftStrategyP1cToP1b_eq]

theorem expectedCost_liftStrategyP1cToP1b_eq [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    expectedCost M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) =
      expectedCost M (infoP1c M) h₁ h₂ :=
  expectedCost_eq_of_stageStateActionPMF_eq M (infoP1b M) (infoP1c M)
    (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) h₁ h₂
    (stageStateActionPMF_liftStrategyP1cToP1b_eq M h₁ h₂)

/-- Asymmetric optimality predicate for unrestricted behavioral strategy pairs $(g_1, g_2)$ under an
information structure `I`. -/
def IsOptimalAsymmetric [Fintype X₀] [Fintype X] [Fintype U] {Priv : ℕ → Type*}
    {InitComm : Type v} {Incr : ℕ → Type v}
    (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) : Prop :=
  ∀ h₁ h₂ : AgentStrategy Priv InitComm Incr U T,
    expectedCost M I g₁ g₂ ≤ expectedCost M I h₁ h₂

lemma isOptimalAsymmetric_def [Fintype X₀] [Fintype X] [Fintype U] {Priv : ℕ → Type*}
    {InitComm : Type v} {Incr : ℕ → Type v}
    (I : InfoStructure X₀ X U W₀ W Priv InitComm Incr) {T : ℕ}
    (g₁ g₂ : AgentStrategy Priv InitComm Incr U T) :
    IsOptimalAsymmetric M I g₁ g₂ =
      (∀ h₁ h₂ : AgentStrategy Priv InitComm Incr U T,
        expectedCost M I g₁ g₂ ≤ expectedCost M I h₁ h₂) := rfl

@[simp, grind =]
lemma isOptimalAsymmetric_iff [Fintype X₀] [Fintype X] [Fintype U] {Priv : ℕ → Type*}
    {InitComm : Type v} {Incr : ℕ → Type v}
    {I : InfoStructure X₀ X U W₀ W Priv InitComm Incr} {T : ℕ}
    {g₁ g₂ : AgentStrategy Priv InitComm Incr U T} :
    IsOptimalAsymmetric M I g₁ g₂ ↔
      ∀ h₁ h₂ : AgentStrategy Priv InitComm Incr U T,
        expectedCost M I g₁ g₂ ≤ expectedCost M I h₁ h₂ := Iff.rfl

/-- Bidirectional asymmetric cost matching between `infoP1b` and `infoP1c`: every strategy pair in
`infoP1b` admits a strategy pair in `infoP1c` with identical expected cost, and conversely. -/
theorem exists_strategyPair_expectedCost_eq_infoP1b_infoP1c
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} :
    (∀ g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
      ∃ h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
        expectedCost M (infoP1c M) h₁ h₂ = expectedCost M (infoP1b M) g₁ g₂) ∧
    (∀ h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
      ∃ g₁ g₂ : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
        expectedCost M (infoP1b M) g₁ g₂ = expectedCost M (infoP1c M) h₁ h₂) :=
  ⟨fun g₁ g₂ ↦ ⟨reducedStrategy₁ M g₁ g₂, reducedStrategy₂ M g₁ g₂,
      expectedCost_reducedStrategy_eq M g₁ g₂⟩,
   fun h₁ h₂ ↦ ⟨liftStrategyP1cToP1b h₁, liftStrategyP1cToP1b h₂,
      expectedCost_liftStrategyP1cToP1b_eq M h₁ h₂⟩⟩

/-- Equivalence of asymmetric optimality between `infoP1c` and `infoP1b`: a current-state strategy
pair $(h_1, h_2)$ is optimal among all asymmetric strategy pairs in `infoP1c` if and only if its
lift to `infoP1b` is optimal among all asymmetric full-history strategy pairs in `infoP1b`. -/
theorem isOptimalAsymmetric_liftStrategyP1cToP1b_iff
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    (h₁ h₂ : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    IsOptimalAsymmetric M (infoP1b M) (liftStrategyP1cToP1b h₁) (liftStrategyP1cToP1b h₂) ↔
      IsOptimalAsymmetric M (infoP1c M) h₁ h₂ := by
  rw [isOptimalAsymmetric_iff, isOptimalAsymmetric_iff]
  constructor
  · intro hopt h₁' h₂'
    rw [← expectedCost_liftStrategyP1cToP1b_eq M h₁ h₂,
      ← expectedCost_liftStrategyP1cToP1b_eq M h₁' h₂']
    exact hopt (liftStrategyP1cToP1b h₁') (liftStrategyP1cToP1b h₂')
  · intro hopt g₁ g₂
    rw [expectedCost_liftStrategyP1cToP1b_eq M h₁ h₂, ← expectedCost_reducedStrategy_eq M g₁ g₂]
    exact hopt (reducedStrategy₁ M g₁ g₂) (reducedStrategy₂ M g₁ g₂)

/-- Infimum of asymmetric expected costs in `infoP1b` equals that in `infoP1c`. -/
theorem iInf_expectedCost_infoP1b_eq_infoP1c
    [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ} :
    (⨅ p : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T ×
        AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
      expectedCost M (infoP1b M) p.1 p.2) =
    (⨅ q : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T ×
        AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T,
      expectedCost M (infoP1c M) q.1 q.2) := by
  have hrange :
      Set.range (fun p : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T ×
          AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T ↦
        expectedCost M (infoP1b M) p.1 p.2) =
      Set.range (fun q : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T ×
          AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T ↦
        expectedCost M (infoP1c M) q.1 q.2) := by
    ext r
    constructor
    · rintro ⟨⟨g₁, g₂⟩, rfl⟩
      exact ⟨(reducedStrategy₁ M g₁ g₂, reducedStrategy₂ M g₁ g₂),
        expectedCost_reducedStrategy_eq M g₁ g₂⟩
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      exact ⟨(liftStrategyP1cToP1b h₁, liftStrategyP1cToP1b h₂),
        expectedCost_liftStrategyP1cToP1b_eq M h₁ h₂⟩
  change sInf (Set.range _) = sInf (Set.range _)
  rw [hrange]

end AsymmetricReduction

end Papers.arxiv_2307_07150
