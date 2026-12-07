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
public import Papers.arxiv_2307_07150.AsymmetricReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Strategy Hierarchy and Delayed-Sharing Separation

This module formalizes under standard Lean axioms the symmetric optimal expected-cost ordering
comparing one-step delayed sharing (`infoP1a`) and full local history (`infoP1b`) against reduced
local history (`infoP1c`), together with the two-stage stationary-local-state counterexample
demonstrating that optimal symmetric performance under `infoP1c` can be strictly worse than optimal
symmetric performance under `infoP1a`.

## Main declarations

- `Papers.arxiv_2307_07150.optimalExpectedCost_infoP1a_le_infoP1c`,
  `Papers.arxiv_2307_07150.optimalExpectedCost_infoP1b_le_infoP1c`: symmetric optimal cost
  dominance of `infoP1a` and `infoP1b` over `infoP1c`.
- `Papers.arxiv_2307_07150.example3Team`: two-stage binary-state, binary-action team with
  independent $\mathrm{Bernoulli}(1/2)$ initial local states, stationary local transitions, and
  stage costs $k_0(x, u) = 10 \cdot \mathbf{1}_{\{u_1 \neq 0 \land u_2 \neq 0\}}$ and
  $k_1(x, u) = \mathbf{1}_{\{\neg (u_1 = x_2 \land u_2 = x_1)\}}$.
- `Papers.arxiv_2307_07150.example3StrategyP1a`,
  `Papers.arxiv_2307_07150.isDeterministicStrategy_example3StrategyP1a`,
  `Papers.arxiv_2307_07150.example3_expectedCost_strategyP1a`,
  `Papers.arxiv_2307_07150.example3_isOptimalSymmetric_strategyP1a`: optimal zero-cost symmetric
  behavioral strategy under `infoP1a`.
- `Papers.arxiv_2307_07150.example3PaperStrategyP1c`,
  `Papers.arxiv_2307_07150.example3_expectedCost_paperStrategyP1c`,
  `Papers.arxiv_2307_07150.example3_not_isOptimalSymmetric_paperStrategyP1c`: evaluation of the
  randomized $\mathrm{Bernoulli}(1/2)$ second-stage strategy under `infoP1c` at expected cost
  $3/4$, and proof that it is not optimal under `infoP1c`.
- `Papers.arxiv_2307_07150.example3OptStrategyP1c`,
  `Papers.arxiv_2307_07150.isDeterministicStrategy_example3OptStrategyP1c`,
  `Papers.arxiv_2307_07150.example3_expectedCost_optStrategyP1c`,
  `Papers.arxiv_2307_07150.example3_expectedCost_infoP1c_ge_half`,
  `Papers.arxiv_2307_07150.example3_isOptimalSymmetric_optStrategyP1c`,
  `Papers.arxiv_2307_07150.example3_optimalExpectedCost_infoP1c_eq_half`,
  `Papers.arxiv_2307_07150.example3_optimalExpectedCost_infoP1a_lt_infoP1c`: sharp symmetric
  expected-cost lower bound $1/2$ under `infoP1c`, optimality of $U^i_1 = 0$, $U^i_2 = X^i_2$, and
  strict separation $0 < 1/2$ between optimal symmetric costs in `infoP1a` and `infoP1c`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.07150v1`):

- Section V, comparison of optimal symmetric performance (`main.tex:834-837`):
  `optimalExpectedCost_infoP1a_le_infoP1c`, `optimalExpectedCost_infoP1b_le_infoP1c`.
- Section V, Example 3 (`main.tex:839-869`): `example3Team`, `example3StrategyP1a`,
  `isDeterministicStrategy_example3StrategyP1a`, `example3_expectedCost_strategyP1a`,
  `example3_isOptimalSymmetric_strategyP1a`, `example3PaperStrategyP1c`,
  `example3_expectedCost_paperStrategyP1c`, `example3OptStrategyP1c`,
  `isDeterministicStrategy_example3OptStrategyP1c`, `example3_expectedCost_optStrategyP1c`,
  `example3_not_isOptimalSymmetric_paperStrategyP1c`, `example3_expectedCost_infoP1c_ge_half`,
  `example3_isOptimalSymmetric_optStrategyP1c`, `example3_optimalExpectedCost_infoP1c_eq_half`,
  `example3_optimalExpectedCost_infoP1a_lt_infoP1c`.

## Formalization Notes

In Section V, Example 3 (`main.tex:866-868`, `arXiv:2307.07150v1`), the symmetric strategy choosing
$U^i_1 = 0$ at $t = 1$ and $U^i_2 \sim \mathrm{Bernoulli}(1/2)$ at $t = 2$ does incur expected cost
$3/4 = 0.75$ (`example3_expectedCost_paperStrategyP1c`), as stated in the text. However, this
strategy is not optimal for Problem P1c (`example3_not_isOptimalSymmetric_paperStrategyP1c`). Under
the reduced local history information structure of Problem P1c (`main.tex:326`), each agent $i$
observes its current local state $P^i_2 = X^i_2$ at $t = 2$. Since local states are stationary and
independent $\mathrm{Bernoulli}(1/2)$, the deterministic symmetric strategy choosing $U^i_1 = 0$
and $U^i_2 = X^i_2$ (`example3OptStrategyP1c`) matches $(U^1_2, U^2_2) = (X^2_2, X^1_2)$ whenever
$X^1_2 = X^2_2$, achieving expected cost $1/2 = 0.5 < 0.75$
(`example3_expectedCost_optStrategyP1c`). Moreover, $1/2$ is the exact minimum expected cost over
all randomized or deterministic symmetric strategies in Problem P1c
(`example3_expectedCost_infoP1c_ge_half`, `example3_isOptimalSymmetric_optStrategyP1c`), preserving
the section's main qualitative conclusion that optimal symmetric performance in Problem P1c ($1/2$)
is strictly worse than optimal symmetric performance in Problem P1a ($0$,
`example3_optimalExpectedCost_infoP1a_lt_infoP1c`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2307_07150

universe u

/-! ### Symmetric Optimal Cost Hierarchy -/

/-- Any optimal symmetric strategy under one-step delayed sharing (`infoP1a`) achieves expected
cost at most the symmetric expected cost of every behavioral strategy under reduced local history
(`infoP1c`). -/
theorem optimalExpectedCost_infoP1a_le_infoP1c {X₀ X U : Type u} {W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    {g_a : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U) × (X × X)) U T}
    (hga : IsOptimalSymmetric M (infoP1a M) (T := T) g_a)
    (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    expectedCost M (infoP1a M) g_a g_a ≤ expectedCost M (infoP1c M) g_c g_c := by
  rw [← expectedCost_liftStrategyP1cToP1a_eq M g_c g_c]
  exact hga (liftStrategyP1cToP1a g_c)

/-- Any optimal symmetric strategy under full local history (`infoP1b`) achieves expected cost at
most the symmetric expected cost of every behavioral strategy under reduced local history
(`infoP1c`). -/
theorem optimalExpectedCost_infoP1b_le_infoP1c {X₀ U : Type u} {X W₀ W : Type*}
    (M : DecentralizedTeam X₀ X U W₀ W) [Fintype X₀] [Fintype X] [Fintype U] {T : ℕ}
    {g_b : AgentStrategy (LocalHistory X) X₀ (fun _ ↦ X₀ × (U × U)) U T}
    (hgb : IsOptimalSymmetric M (infoP1b M) (T := T) g_b)
    (g_c : AgentStrategy (fun _ ↦ X) X₀ (fun _ ↦ X₀ × (U × U)) U T) :
    expectedCost M (infoP1b M) g_b g_b ≤ expectedCost M (infoP1c M) g_c g_c := by
  rw [← expectedCost_liftStrategyP1cToP1b_eq M g_c g_c]
  exact hgb (liftStrategyP1cToP1b g_c)

/-! ### Stationary Binary Team Separating `infoP1a` and `infoP1c` -/

/-- Two-stage binary-state, binary-action decentralized team with trivial shared state, independent
$\mathrm{Bernoulli}(1/2)$ initial local states, stationary local transitions, initial-stage action
penalty $10 \cdot \mathbf{1}_{\{u_1 \neq 0 \land u_2 \neq 0\}}$, and second-stage state-swapping
mismatch cost $\mathbf{1}_{\{\neg (u_1 = x_2 \land u_2 = x_1)\}}$. -/
@[simps]
noncomputable def example3Team : DecentralizedTeam Unit (Fin 2) (Fin 2) Unit Unit where
  initShared := PMF.pure ()
  initLocal :=
    (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  distShared := PMF.pure ()
  distLocal := PMF.pure ()
  stepShared _ _ _ _ := ()
  stepLocal _ x _ _ _ := x
  stageCost
    | 0, _, u => if u.1 ≠ 0 ∧ u.2 ≠ 0 then 10 else 0
    | _ + 1, x, u => if u.1 = x.2.2 ∧ u.2 = x.2.1 then 0 else 1

@[simp, grind =]
lemma example3Team_stageCost_zero (x : Unit × Fin 2 × Fin 2) (u : Fin 2 × Fin 2) :
    example3Team.stageCost 0 x u = if u.1 ≠ 0 ∧ u.2 ≠ 0 then 10 else 0 := rfl

@[simp, grind =]
lemma example3Team_stageCost_succ (t : ℕ) (x : Unit × Fin 2 × Fin 2) (u : Fin 2 × Fin 2) :
    example3Team.stageCost (t + 1) x u = if u.1 = x.2.2 ∧ u.2 = x.2.1 then 0 else 1 := rfl

private lemma example3Team_stageCost_nonneg (t : ℕ) (x : Unit × Fin 2 × Fin 2)
    (u : Fin 2 × Fin 2) : 0 ≤ example3Team.stageCost t x u := by
  cases t <;> simp only [example3Team_stageCost_zero, example3Team_stageCost_succ] <;>
    split_ifs <;> norm_num

private lemma toReal_example3Team_initLocal (x : Fin 2) :
    (example3Team.initLocal x).toReal = 1 / 2 := by
  fin_cases x
  · change (example3Team.initLocal 0).toReal = 1 / 2
    rw [example3Team_initLocal, ProbabilityTheory.IsProbDist.toReal_toPMF_apply,
      ProbabilityTheory.binaryPrior_zero]
  · change (example3Team.initLocal 1).toReal = 1 / 2
    rw [example3Team_initLocal, ProbabilityTheory.IsProbDist.toReal_toPMF_apply,
      ProbabilityTheory.binaryPrior_one]
    norm_num

private lemma toReal_example3Team_initStatePMF (x : Unit × Fin 2 × Fin 2) :
    (example3Team.initStatePMF x).toReal = 1 / 4 := by
  rcases x with ⟨⟨⟩, x₁, x₂⟩
  rw [DecentralizedTeam.initStatePMF_apply, example3Team_initShared, PMF.pure_apply]
  simp only [↓reduceIte, one_mul, ENNReal.toReal_mul, toReal_example3Team_initLocal]
  norm_num

private lemma example3Team_distPMF : example3Team.distPMF = PMF.pure ((), (), ()) := by
  ext ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  simp

private lemma example3Team_nextJointState (t : ℕ) (x : Unit × Fin 2 × Fin 2)
    (u : Fin 2 × Fin 2) (w : Unit × Unit × Unit) :
    example3Team.nextJointState t x u w = x := by
  rcases x with ⟨⟨⟩, x₁, x₂⟩
  rfl

private lemma pmf_map_eq_bind_pure {α β : Type*} (μ : PMF α) (f : α → β) :
    μ.map f = μ.bind (fun a ↦ PMF.pure (f a)) := by
  ext b
  rw [PMF.map_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases h : b = f a <;> simp [PMF.pure_apply, h]

private lemma sum_toReal_bind_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → PMF β) (k : β → ℝ) :
    (∑ b : β, ((μ.bind f) b).toReal * k b) =
      ∑ a : α, (μ a).toReal * ∑ b : β, ((f a) b).toReal * k b := by
  have hbind : ∀ b : β, ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * ((f a) b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · intro a _
      exact ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma sum_toReal_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (k : β → ℝ) :
    (∑ b : β, ((μ.map f) b).toReal * k b) =
      ∑ a : α, (μ a).toReal * k (f a) := by
  classical
  rw [pmf_map_eq_bind_pure, sum_toReal_bind_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg ((μ a).toReal * ·) ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact absurd (Finset.mem_univ (f a)) hmem

/-! ### Optimal Zero-Cost Strategy Under `infoP1a` -/

/-- Deterministic symmetric behavioral strategy for `example3Team` under `infoP1a`: at $t = 0$,
choose action $0$; at $t = 1$, choose the current local state $x_i$ when the observed initial local
states $(x_{1,1}, x_{2,1})$ agree, and flip $x_i$ (`1 - x_i`) when they differ. -/
noncomputable def example3StrategyP1a :
    AgentStrategy (fun _ ↦ Fin 2) Unit
      (fun _ ↦ Unit × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2) 2
  | ⟨0, _⟩, _, _ => PMF.pure 0
  | ⟨1, _⟩, x_i, (_, (_, _, (x₁_1, x₂_1))) =>
      if x₁_1 = x₂_1 then PMF.pure x_i else PMF.pure (if x_i = 0 then 1 else 0)

@[simp, grind =]
lemma example3StrategyP1a_zero (x_i : Fin 2)
    (c : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (0 : Fin 2).val) :
    example3StrategyP1a (0 : Fin 2) x_i c = PMF.pure 0 := rfl

@[simp, grind =]
lemma example3StrategyP1a_one (x_i : Fin 2)
    (c : HistoryPrefix Unit (fun _ ↦ Unit × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (1 : Fin 2).val) :
    example3StrategyP1a (1 : Fin 2) x_i c =
      if c.2.2.2.1 = c.2.2.2.2 then PMF.pure x_i else PMF.pure (if x_i = 0 then 1 else 0) :=
  rfl

/-- The delayed-sharing strategy `example3StrategyP1a` is deterministic. -/
theorem isDeterministicStrategy_example3StrategyP1a :
    IsDeterministicStrategy example3StrategyP1a := by
  intro t p c
  fin_cases t
  · exact ⟨0, rfl⟩
  · change ∃ u : Fin 2, example3StrategyP1a 1 p c = PMF.pure u
    by_cases h : c.2.2.2.1 = c.2.2.2.2
    · exact ⟨p, by rw [example3StrategyP1a_one, ite_eq_left (hc := h)]⟩
    · exact ⟨if p = 0 then 1 else 0, by rw [example3StrategyP1a_one, ite_eq_right (hnc := h)]⟩

private lemma stageStateActionPMF_example3StrategyP1a_zero :
    stageStateActionPMF example3Team (infoP1a example3Team)
      example3StrategyP1a example3StrategyP1a 0 =
      example3Team.initStatePMF.map fun x ↦ (x, (0, 0)) := by
  rw [stageStateActionPMF_eq_rollout_bind]
  change ((rollout example3Team (infoP1a example3Team)
      example3StrategyP1a example3StrategyP1a 0 (Nat.zero_le 2)).bind fun ⟨x, p, c⟩ ↦
        (example3StrategyP1a 0 p.1 c).bind fun u₁ ↦
          (example3StrategyP1a 0 p.2 c).map fun u₂ ↦ (x, (u₁, u₂))) = _
  rw [rollout_zero, PMF.bind_map]
  simp [Function.comp_def, pmf_map_eq_bind_pure]

private lemma stageStateActionPMF_example3StrategyP1a_one :
    stageStateActionPMF example3Team (infoP1a example3Team)
      example3StrategyP1a example3StrategyP1a 1 =
      example3Team.initStatePMF.map fun x ↦ (x, (x.2.2, x.2.1)) := by
  have hroll1 :
      rollout example3Team (infoP1a example3Team)
        example3StrategyP1a example3StrategyP1a 1 (by decide) =
        example3Team.initStatePMF.map fun x ↦
          (x, (x.2.1, x.2.2), ((), ((), (0, 0), (x.2.1, x.2.2)))) := by
    rw [rollout_succ (t := 0), rollout_zero, PMF.bind_map, pmf_map_eq_bind_pure]
    refine congrArg (example3Team.initStatePMF.bind ·) (funext fun ⟨⟨⟩, x₁, x₂⟩ ↦ ?_)
    change ((example3StrategyP1a 0 x₁ ()).bind fun u₁ ↦
      (example3StrategyP1a 0 x₂ ()).bind fun u₂ ↦
        example3Team.distPMF.map fun w ↦ _) = _
    simp [example3Team_distPMF, example3Team_nextJointState, pmf_map_eq_bind_pure]
  rw [stageStateActionPMF_eq_rollout_bind]
  change ((rollout example3Team (infoP1a example3Team)
      example3StrategyP1a example3StrategyP1a 1 (by decide)).bind fun ⟨x, p, c⟩ ↦
        (example3StrategyP1a 1 p.1 c).bind fun u₁ ↦
          (example3StrategyP1a 1 p.2 c).map fun u₂ ↦ (x, (u₁, u₂))) = _
  rw [hroll1, PMF.bind_map, pmf_map_eq_bind_pure]
  refine congrArg (example3Team.initStatePMF.bind ·) (funext fun ⟨⟨⟩, x₁, x₂⟩ ↦ ?_)
  dsimp only [Function.comp_def]
  fin_cases x₁ <;> fin_cases x₂ <;>
    simp [Fin.zero_eta, Fin.mk_one, pmf_map_eq_bind_pure]

/-- Under `infoP1a`, the symmetric strategy `example3StrategyP1a` incurs zero expected cost on
`example3Team`. -/
theorem example3_expectedCost_strategyP1a :
    expectedCost example3Team (infoP1a example3Team)
      example3StrategyP1a example3StrategyP1a = 0 := by
  rw [expectedCost_def, Fin.sum_univ_two,
    stageStateActionPMF_example3StrategyP1a_zero,
    stageStateActionPMF_example3StrategyP1a_one,
    sum_toReal_map_mul, sum_toReal_map_mul]
  simp

/-- The symmetric strategy `example3StrategyP1a` is optimal under `infoP1a` on `example3Team`. -/
theorem example3_isOptimalSymmetric_strategyP1a :
    IsOptimalSymmetric example3Team (infoP1a example3Team) example3StrategyP1a := by
  intro h
  rw [example3_expectedCost_strategyP1a]
  exact expectedCost_nonneg example3Team (infoP1a example3Team) h h fun t x u ↦
    example3Team_stageCost_nonneg t.val x u

/-! ### Closed-Form Objective, Repair, and Sharp Lower Bound Under `infoP1c` -/

/-- Behavioral strategy for `example3Team` under `infoP1c` choosing $U^i_1 = 0$ at $t = 0$ and
uniformly randomizing $U^i_2 \sim \mathrm{Bernoulli}(1/2)$ at $t = 1$. -/
noncomputable def example3PaperStrategyP1c :
    AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2
  | ⟨0, _⟩, _, _ => PMF.pure 0
  | ⟨1, _⟩, _, _ =>
      (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF

@[simp, grind =]
lemma example3PaperStrategyP1c_zero (x_i : Fin 2) (c : Unit) :
    example3PaperStrategyP1c (0 : Fin 2) x_i c = PMF.pure 0 := rfl

@[simp, grind =]
lemma example3PaperStrategyP1c_one (x_i : Fin 2) (c : Unit × (Unit × (Fin 2 × Fin 2))) :
    example3PaperStrategyP1c (1 : Fin 2) x_i c =
      (ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF :=
  rfl

/-- Deterministic symmetric behavioral strategy for `example3Team` under `infoP1c` choosing
$U^i_1 = 0$ at $t = 0$ and matching the current local state $U^i_2 = X^i_2$ at $t = 1$. -/
noncomputable def example3OptStrategyP1c :
    AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2
  | ⟨0, _⟩, _, _ => PMF.pure 0
  | ⟨1, _⟩, x_i, _ => PMF.pure x_i

@[simp, grind =]
lemma example3OptStrategyP1c_zero (x_i : Fin 2) (c : Unit) :
    example3OptStrategyP1c (0 : Fin 2) x_i c = PMF.pure 0 := rfl

@[simp, grind =]
lemma example3OptStrategyP1c_one (x_i : Fin 2) (c : Unit × (Unit × (Fin 2 × Fin 2))) :
    example3OptStrategyP1c (1 : Fin 2) x_i c = PMF.pure x_i := rfl

/-- The current-state strategy `example3OptStrategyP1c` is deterministic. -/
theorem isDeterministicStrategy_example3OptStrategyP1c :
    IsDeterministicStrategy example3OptStrategyP1c := by
  intro t p c
  fin_cases t
  · exact ⟨0, rfl⟩
  · exact ⟨p, rfl⟩

private lemma pmf_fin2_toReal_zero_eq (μ : PMF (Fin 2)) :
    (μ 0).toReal = 1 - (μ 1).toReal := by
  have h : (μ 0).toReal + (μ 1).toReal = 1 := by
    rw [← Fin.sum_univ_two fun u ↦ (μ u).toReal]
    exact μ.sum_toReal_eq_one
  linarith

private lemma pmf_fin2_toReal_le_one (μ : PMF (Fin 2)) (u : Fin 2) :
    (μ u).toReal ≤ 1 := by
  have h : (μ 0).toReal + (μ 1).toReal = 1 := by
    rw [← Fin.sum_univ_two fun v ↦ (μ v).toReal]
    exact μ.sum_toReal_eq_one
  have h0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ (μ 1).toReal := ENNReal.toReal_nonneg
  fin_cases u
  · change (μ 0).toReal ≤ 1
    linarith
  · change (μ 1).toReal ≤ 1
    linarith

private lemma stageStateActionPMF_example3_infoP1c_zero
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    stageStateActionPMF example3Team (infoP1c example3Team) h h 0 =
      example3Team.initStatePMF.bind fun x ↦
        (h 0 x.2.1 ()).bind fun u₁ ↦
          (h 0 x.2.2 ()).map fun u₂ ↦ (x, (u₁, u₂)) := by
  rw [stageStateActionPMF_eq_rollout_bind]
  change ((rollout example3Team (infoP1c example3Team) h h 0 (Nat.zero_le 2)).bind
      fun ⟨x, p, c⟩ ↦ (h 0 p.1 c).bind fun u₁ ↦ (h 0 p.2 c).map fun u₂ ↦ (x, (u₁, u₂))) = _
  rw [rollout_zero, PMF.bind_map]
  rfl

private lemma stageStateActionPMF_example3_infoP1c_one
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    stageStateActionPMF example3Team (infoP1c example3Team) h h 1 =
      example3Team.initStatePMF.bind fun x ↦
        (h 0 x.2.1 ()).bind fun u₀₁ ↦
          (h 0 x.2.2 ()).bind fun u₀₂ ↦
            (h 1 x.2.1 ((), ((), (u₀₁, u₀₂)))).bind fun u₁ ↦
              (h 1 x.2.2 ((), ((), (u₀₁, u₀₂)))).map fun u₂ ↦ (x, (u₁, u₂)) := by
  have hroll1 :
      rollout example3Team (infoP1c example3Team) h h 1 (by decide) =
        example3Team.initStatePMF.bind fun x ↦
          (h 0 x.2.1 ()).bind fun u₀₁ ↦
            (h 0 x.2.2 ()).map fun u₀₂ ↦
              (x, (x.2.1, x.2.2), ((), ((), (u₀₁, u₀₂)))) := by
    rw [rollout_succ (t := 0), rollout_zero, PMF.bind_map]
    refine congrArg (example3Team.initStatePMF.bind ·) (funext fun ⟨⟨⟩, x₁, x₂⟩ ↦ ?_)
    change ((h 0 x₁ ()).bind fun u₀₁ ↦
      (h 0 x₂ ()).bind fun u₀₂ ↦
        example3Team.distPMF.map fun w ↦ _) = _
    simp [example3Team_distPMF, example3Team_nextJointState, pmf_map_eq_bind_pure]
  rw [stageStateActionPMF_eq_rollout_bind]
  change ((rollout example3Team (infoP1c example3Team) h h 1 (by decide)).bind
      fun ⟨x, p, c⟩ ↦ (h 1 p.1 c).bind fun u₁ ↦ (h 1 p.2 c).map fun u₂ ↦ (x, (u₁, u₂))) = _
  rw [hroll1, PMF.bind_bind]
  refine congrArg (example3Team.initStatePMF.bind ·) (funext fun x ↦ ?_)
  rw [PMF.bind_bind]
  refine congrArg ((h 0 x.2.1 ()).bind ·) (funext fun u₀₁ ↦ ?_)
  rw [PMF.bind_map]
  rfl

private lemma sum_stageCost_one_eq (x₁ x₂ : Fin 2) (pA pB : PMF (Fin 2)) :
    (∑ u₁ : Fin 2, (pA u₁).toReal *
      ∑ u₂ : Fin 2, (pB u₂).toReal * example3Team.stageCost 1 ((), x₁, x₂) (u₁, u₂)) =
      1 - (pA x₂).toReal * (pB x₁).toReal := by
  have hA := pmf_fin2_toReal_zero_eq pA
  have hB := pmf_fin2_toReal_zero_eq pB
  fin_cases x₁ <;> fin_cases x₂
  · simp only [Fin.zero_eta, Fin.isValue, example3Team_stageCost, mul_ite, mul_zero, mul_one,
      Fin.sum_univ_two, and_true, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [hA, hB]; ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, example3Team_stageCost, mul_ite, mul_zero,
      mul_one, Fin.sum_univ_two, and_true, one_ne_zero, and_false, ↓reduceIte, zero_ne_one,
      zero_add]
    rw [hA, hB]; ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, example3Team_stageCost, mul_ite, mul_zero,
      mul_one, Fin.sum_univ_two, zero_ne_one, and_false, ↓reduceIte, and_true, add_zero,
      one_ne_zero]
    rw [hA, hB]; ring
  · simp only [Fin.mk_one, Fin.isValue, example3Team_stageCost, mul_ite, mul_zero, mul_one,
      Fin.sum_univ_two, zero_ne_one, and_false, ↓reduceIte, and_true, add_zero]
    rw [hA, hB]; ring

/-- Closed-form decomposition of the symmetric expected cost on `example3Team` under `infoP1c`
for any behavioral strategy `h`. -/
private lemma example3_expectedCost_infoP1c_eq
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    expectedCost example3Team (infoP1c example3Team) h h =
      5 / 2 * ((h 0 0 () 1).toReal + (h 0 1 () 1).toReal) ^ 2 +
      (1 - ∑ u₀₁ : Fin 2, ∑ u₀₂ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
        (1 / 4) * (h 0 x₁ () u₀₁).toReal * (h 0 x₂ () u₀₂).toReal *
          (h 1 x₁ ((), ((), (u₀₁, u₀₂))) x₂).toReal *
          (h 1 x₂ ((), ((), (u₀₁, u₀₂))) x₁).toReal) := by
  rw [expectedCost_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    stageStateActionPMF_example3_infoP1c_zero,
    stageStateActionPMF_example3_infoP1c_one]
  have hstage0 :
      (∑ xu : (Unit × Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        (((example3Team.initStatePMF.bind fun x ↦
          (h 0 x.2.1 ()).bind fun u₁ ↦
            (h 0 x.2.2 ()).map fun u₂ ↦ (x, (u₁, u₂))) xu).toReal *
          example3Team.stageCost 0 xu.1 xu.2)) =
      5 / 2 * ((h 0 0 () 1).toReal + (h 0 1 () 1).toReal) ^ 2 := by
    rw [sum_toReal_bind_mul]
    simp_rw [sum_toReal_bind_mul, sum_toReal_map_mul, toReal_example3Team_initStatePMF]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue,
      example3Team_stageCost_zero, ne_eq, not_true_eq_false, one_ne_zero, not_false_eq_true,
      and_self, and_false, false_and, ↓reduceIte]
    ring
  have hstage1 :
      (∑ xu : (Unit × Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        (((example3Team.initStatePMF.bind fun x ↦
          (h 0 x.2.1 ()).bind fun u₀₁ ↦
            (h 0 x.2.2 ()).bind fun u₀₂ ↦
              (h 1 x.2.1 ((), ((), (u₀₁, u₀₂)))).bind fun u₁ ↦
                (h 1 x.2.2 ((), ((), (u₀₁, u₀₂)))).map fun u₂ ↦ (x, (u₁, u₂))) xu).toReal *
          example3Team.stageCost 1 xu.1 xu.2)) =
      1 - ∑ u₀₁ : Fin 2, ∑ u₀₂ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
        (1 / 4) * (h 0 x₁ () u₀₁).toReal * (h 0 x₂ () u₀₂).toReal *
          (h 1 x₁ ((), ((), (u₀₁, u₀₂))) x₂).toReal *
          (h 1 x₂ ((), ((), (u₀₁, u₀₂))) x₁).toReal := by
    rw [sum_toReal_bind_mul]
    simp_rw [sum_toReal_bind_mul, sum_toReal_map_mul, toReal_example3Team_initStatePMF,
      Fintype.sum_prod_type, Fintype.sum_unique]
    have hinner : ∀ x₁ x₂ u₀₁ u₀₂ : Fin 2,
        (∑ u₁ : Fin 2, (h 1 x₁ ((), ((), (u₀₁, u₀₂))) u₁).toReal *
          ∑ u₂ : Fin 2, (h 1 x₂ ((), ((), (u₀₁, u₀₂))) u₂).toReal *
            example3Team.stageCost 1 ((), x₁, x₂) (u₁, u₂)) =
        1 - (h 1 x₁ ((), ((), (u₀₁, u₀₂))) x₂).toReal *
          (h 1 x₂ ((), ((), (u₀₁, u₀₂))) x₁).toReal :=
      fun x₁ x₂ u₀₁ u₀₂ ↦
        sum_stageCost_one_eq x₁ x₂ (h 1 x₁ ((), ((), (u₀₁, u₀₂)))) (h 1 x₂ ((), ((), (u₀₁, u₀₂))))
    simp_rw [hinner]
    have hp0 := pmf_fin2_toReal_zero_eq (h 0 0 ())
    have hp1 := pmf_fin2_toReal_zero_eq (h 0 1 ())
    simp only [Fin.sum_univ_two, Fin.isValue]
    rw [hp0, hp1]
    ring
  rw [hstage0, hstage1]

/-- Under `infoP1c`, the randomized strategy `example3PaperStrategyP1c` incurs expected cost
$3/4 = 0.75$ on `example3Team`. -/
theorem example3_expectedCost_paperStrategyP1c :
    expectedCost example3Team (infoP1c example3Team)
      example3PaperStrategyP1c example3PaperStrategyP1c = 3 / 4 := by
  have hhalf : ∀ (x : Fin 2) (c : Unit × (Unit × (Fin 2 × Fin 2))) (u : Fin 2),
      (example3PaperStrategyP1c 1 x c u).toReal = 1 / 2 := by
    intro x c u
    rw [example3PaperStrategyP1c_one]
    exact toReal_example3Team_initLocal u
  rw [example3_expectedCost_infoP1c_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, example3PaperStrategyP1c_zero, hhalf,
    PMF.pure_apply, one_ne_zero, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one]
  norm_num

/-- Under `infoP1c`, the current-state matching strategy `example3OptStrategyP1c` incurs expected
cost $1/2 = 0.5$ on `example3Team`. -/
theorem example3_expectedCost_optStrategyP1c :
    expectedCost example3Team (infoP1c example3Team)
      example3OptStrategyP1c example3OptStrategyP1c = 1 / 2 := by
  rw [example3_expectedCost_infoP1c_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, example3OptStrategyP1c_zero, example3OptStrategyP1c_one,
    PMF.pure_apply, one_ne_zero, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one]
  norm_num

/-- The randomized strategy `example3PaperStrategyP1c` (expected cost $3/4$) is not an optimal
symmetric strategy under `infoP1c`, since `example3OptStrategyP1c` achieves strictly lower expected
cost $1/2$. -/
theorem example3_not_isOptimalSymmetric_paperStrategyP1c :
    ¬ IsOptimalSymmetric example3Team (infoP1c example3Team) example3PaperStrategyP1c := by
  intro hopt
  have hle := hopt example3OptStrategyP1c
  rw [example3_expectedCost_paperStrategyP1c, example3_expectedCost_optStrategyP1c] at hle
  linarith

private lemma bilinear_match_upper_bound {a₀ a₁ b₀ b₁ q₀ q₁ M : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hM₁ : a₀ * b₀ + a₁ * b₁ ≤ M) (hM₂ : a₀ * b₁ + a₁ * b₀ ≤ M) :
    a₀ * b₀ * (1 - q₀) ^ 2 + a₁ * b₁ * q₁ ^ 2 + (a₀ * b₁ + a₁ * b₀) * q₀ * (1 - q₁) ≤ M := by
  have hc00 : 0 ≤ (1 - q₀) * (1 - q₁) * (M - a₀ * b₀) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have hc01 : 0 ≤ (1 - q₀) * q₁ * (M - (a₀ * b₀ + a₁ * b₁)) :=
    mul_nonneg (mul_nonneg (by linarith) hq₁0) (by linarith)
  have hc10 : 0 ≤ q₀ * (1 - q₁) * (M - (a₀ * b₁ + a₁ * b₀)) :=
    mul_nonneg (mul_nonneg hq₀0 (by linarith)) (by linarith)
  have hc11 : 0 ≤ q₀ * q₁ * (M - a₁ * b₁) :=
    mul_nonneg (mul_nonneg hq₀0 hq₁0) (by nlinarith)
  have hq0 : 0 ≤ a₀ * b₀ * q₀ * (1 - q₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha₀ hb₀) hq₀0) (by linarith)
  have hq1 : 0 ≤ a₁ * b₁ * q₁ * (1 - q₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha₁ hb₁) hq₁0) (by linarith)
  have hid :
      M - (a₀ * b₀ * (1 - q₀) ^ 2 + a₁ * b₁ * q₁ ^ 2 + (a₀ * b₁ + a₁ * b₀) * q₀ * (1 - q₁)) =
      (1 - q₀) * (1 - q₁) * (M - a₀ * b₀) +
        (1 - q₀) * q₁ * (M - (a₀ * b₀ + a₁ * b₁)) +
        q₀ * (1 - q₁) * (M - (a₀ * b₁ + a₁ * b₀)) +
        q₀ * q₁ * (M - a₁ * b₁) +
        a₀ * b₀ * q₀ * (1 - q₀) +
        a₁ * b₁ * q₁ * (1 - q₁) := by
    ring
  linarith

private lemma slice_match_sum_eq
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2)
    (u₀₁ u₀₂ : Fin 2) :
    (∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
      (1 / 4) * (h 0 x₁ () u₀₁).toReal * (h 0 x₂ () u₀₂).toReal *
        (h 1 x₁ ((), ((), (u₀₁, u₀₂))) x₂).toReal *
        (h 1 x₂ ((), ((), (u₀₁, u₀₂))) x₁).toReal) =
    ((1 / 2) * (h 0 0 () u₀₁).toReal) * ((1 / 2) * (h 0 0 () u₀₂).toReal) *
        (1 - (h 1 0 ((), ((), (u₀₁, u₀₂))) 1).toReal) ^ 2 +
      ((1 / 2) * (h 0 1 () u₀₁).toReal) * ((1 / 2) * (h 0 1 () u₀₂).toReal) *
        (h 1 1 ((), ((), (u₀₁, u₀₂))) 1).toReal ^ 2 +
      (((1 / 2) * (h 0 0 () u₀₁).toReal) * ((1 / 2) * (h 0 1 () u₀₂).toReal) +
        ((1 / 2) * (h 0 1 () u₀₁).toReal) * ((1 / 2) * (h 0 0 () u₀₂).toReal)) *
        (h 1 0 ((), ((), (u₀₁, u₀₂))) 1).toReal *
        (1 - (h 1 1 ((), ((), (u₀₁, u₀₂))) 1).toReal) := by
  have hq0 := pmf_fin2_toReal_zero_eq (h 1 0 ((), ((), (u₀₁, u₀₂))))
  have hq1 := pmf_fin2_toReal_zero_eq (h 1 1 ((), ((), (u₀₁, u₀₂))))
  simp only [Fin.sum_univ_two, Fin.isValue]
  rw [hq0, hq1]
  ring

/-- Sharp lower bound on `example3Team` under `infoP1c`: every behavioral strategy `h` (randomized
or deterministic) incurs symmetric expected cost at least $1/2$. -/
theorem example3_expectedCost_infoP1c_ge_half
    (h : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2) :
    1 / 2 ≤ expectedCost example3Team (infoP1c example3Team) h h := by
  let p₀ : ℝ := (h 0 0 () 1).toReal
  let p₁ : ℝ := (h 0 1 () 1).toReal
  let sliceMatch (u₀₁ u₀₂ : Fin 2) : ℝ :=
    ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
      (1 / 4) * (h 0 x₁ () u₀₁).toReal * (h 0 x₂ () u₀₂).toReal *
        (h 1 x₁ ((), ((), (u₀₁, u₀₂))) x₂).toReal *
        (h 1 x₂ ((), ((), (u₀₁, u₀₂))) x₁).toReal
  have hp₀0 : 0 ≤ p₀ := ENNReal.toReal_nonneg
  have hp₁0 : 0 ≤ p₁ := ENNReal.toReal_nonneg
  have hp₀_zero : (h 0 0 () 0).toReal = 1 - p₀ := pmf_fin2_toReal_zero_eq (h 0 0 ())
  have hp₁_zero : (h 0 1 () 0).toReal = 1 - p₁ := pmf_fin2_toReal_zero_eq (h 0 1 ())
  have hslice_bound : ∀ (u₀₁ u₀₂ : Fin 2) (M : ℝ),
      ((1 / 2) * (h 0 0 () u₀₁).toReal) * ((1 / 2) * (h 0 0 () u₀₂).toReal) +
        ((1 / 2) * (h 0 1 () u₀₁).toReal) * ((1 / 2) * (h 0 1 () u₀₂).toReal) ≤ M →
      ((1 / 2) * (h 0 0 () u₀₁).toReal) * ((1 / 2) * (h 0 1 () u₀₂).toReal) +
        ((1 / 2) * (h 0 1 () u₀₁).toReal) * ((1 / 2) * (h 0 0 () u₀₂).toReal) ≤ M →
      sliceMatch u₀₁ u₀₂ ≤ M := fun u₀₁ u₀₂ M hM₁ hM₂ ↦ by
    change (∑ x₁ : Fin 2, ∑ x₂ : Fin 2, _) ≤ M
    rw [slice_match_sum_eq h u₀₁ u₀₂]
    exact bilinear_match_upper_bound
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg (pmf_fin2_toReal_le_one _ 1)
      ENNReal.toReal_nonneg (pmf_fin2_toReal_le_one _ 1)
      hM₁ hM₂
  have hb00 : sliceMatch 0 0 ≤ 1 / 4 * ((1 - p₀) ^ 2 + (1 - p₁) ^ 2) := by
    refine hslice_bound 0 0 _ ?_ ?_ <;> rw [hp₀_zero, hp₁_zero]
    · linarith
    · nlinarith [sq_nonneg (p₀ - p₁)]
  have hb01 : sliceMatch 0 1 ≤ 1 / 4 * ((1 - p₀) * p₁ + (1 - p₁) * p₀) := by
    refine hslice_bound 0 1 _ ?_ ?_ <;> rw [hp₀_zero]
    · change (1 / 2 * (1 - p₀)) * (1 / 2 * p₀) + (1 / 2 * (h 0 1 () 0).toReal) * (1 / 2 * p₁) ≤ _
      rw [hp₁_zero]; nlinarith [sq_nonneg (p₀ - p₁)]
    · change (1 / 2 * (1 - p₀)) * (1 / 2 * p₁) + (1 / 2 * (h 0 1 () 0).toReal) * (1 / 2 * p₀) ≤ _
      rw [hp₁_zero]; linarith
  have hb10 : sliceMatch 1 0 ≤ 1 / 4 * (p₀ * (1 - p₁) + p₁ * (1 - p₀)) := by
    refine hslice_bound 1 0 _ ?_ ?_
    · change (1 / 2 * p₀) * (1 / 2 * (h 0 0 () 0).toReal) +
        (1 / 2 * p₁) * (1 / 2 * (h 0 1 () 0).toReal) ≤ _
      rw [hp₀_zero, hp₁_zero]; nlinarith [sq_nonneg (p₀ - p₁)]
    · change (1 / 2 * p₀) * (1 / 2 * (h 0 1 () 0).toReal) +
        (1 / 2 * p₁) * (1 / 2 * (h 0 0 () 0).toReal) ≤ _
      rw [hp₀_zero, hp₁_zero]; linarith
  have hb11 : sliceMatch 1 1 ≤ 1 / 4 * (p₀ ^ 2 + p₁ ^ 2) := by
    refine hslice_bound 1 1 _ ?_ ?_
    · change (1 / 2 * p₀) * (1 / 2 * p₀) + (1 / 2 * p₁) * (1 / 2 * p₁) ≤ _
      linarith
    · change (1 / 2 * p₀) * (1 / 2 * p₁) + (1 / 2 * p₁) * (1 / 2 * p₀) ≤ _
      nlinarith [sq_nonneg (p₀ - p₁)]
  rw [example3_expectedCost_infoP1c_eq]
  change 1 / 2 ≤ 5 / 2 * (p₀ + p₁) ^ 2 + (1 - ∑ u₀₁ : Fin 2, ∑ u₀₂ : Fin 2, sliceMatch u₀₁ u₀₂)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [sq_nonneg (p₀ + p₁), mul_nonneg hp₀0 hp₁0]

/-- The deterministic current-state strategy `example3OptStrategyP1c` is an optimal symmetric
strategy on `example3Team` under `infoP1c` among all behavioral strategies. -/
theorem example3_isOptimalSymmetric_optStrategyP1c :
    IsOptimalSymmetric example3Team (infoP1c example3Team) example3OptStrategyP1c := by
  intro h
  rw [example3_expectedCost_optStrategyP1c]
  exact example3_expectedCost_infoP1c_ge_half h

/-- Every optimal symmetric strategy on `example3Team` under `infoP1c` has expected cost $1/2$. -/
theorem example3_optimalExpectedCost_infoP1c_eq_half
    {g_c : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2}
    (hgc : IsOptimalSymmetric example3Team (infoP1c example3Team) g_c) :
    expectedCost example3Team (infoP1c example3Team) g_c g_c = 1 / 2 :=
  (hgc.expectedCost_eq example3_isOptimalSymmetric_optStrategyP1c).trans
    example3_expectedCost_optStrategyP1c

/-- Strict separation between `infoP1a` and `infoP1c`: on `example3Team`, the optimal symmetric
expected cost under `infoP1a` ($0$) is strictly less than the optimal symmetric expected cost under
`infoP1c` ($1/2$). -/
theorem example3_optimalExpectedCost_infoP1a_lt_infoP1c
    {g_a : AgentStrategy (fun _ ↦ Fin 2) Unit
      (fun _ ↦ Unit × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2) 2}
    {g_c : AgentStrategy (fun _ ↦ Fin 2) Unit (fun _ ↦ Unit × (Fin 2 × Fin 2)) (Fin 2) 2}
    (hga : IsOptimalSymmetric example3Team (infoP1a example3Team) g_a)
    (hgc : IsOptimalSymmetric example3Team (infoP1c example3Team) g_c) :
    expectedCost example3Team (infoP1a example3Team) g_a g_a <
      expectedCost example3Team (infoP1c example3Team) g_c g_c := by
  rw [hga.expectedCost_eq example3_isOptimalSymmetric_strategyP1a,
    example3_expectedCost_strategyP1a,
    example3_optimalExpectedCost_infoP1c_eq_half hgc]
  norm_num

end Papers.arxiv_2307_07150
