module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_14323.RupaAlgorithm
public import Papers.arxiv_2012_14323.Schemes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Water-Filling Relaxation and Optimal-Value Monotonicity

Formalizes per-relay RUPA rate policies (`weightedRupaRates` and `unweightedRupaRates`), the
repaired continuous relaxation upper bound for AFOCUP (`theorem1_weighted_upper_bound`,
`optAFOCUP_le_optRelaxedAFOCUP`), exact reduction to the one-shot closed-form formula under
uniform per-relay request probabilities and interior positivity
(`theorem1_uniform_prob_interior_closed_form`), constant-coefficient linear relaxation bounds, and
monotonicity of optimal freshness in user and server update rates.

## Main declarations

- `Papers.arxiv_2012_14323.weightedRupaWeight`, `weightedRupaRates`, `unweightedRupaRates`:
  probability-weighted and unweighted per-relay RUPA update rate allocations.
- `Papers.arxiv_2012_14323.theorem1_weighted_upper_bound_of_assign`,
  `theorem1_weighted_upper_bound`, `optAFOCUP_le_optRelaxedAFOCUP`: repaired continuous
  water-filling upper bound over all feasible AFOCUP solutions.
- `Papers.arxiv_2012_14323.unweightedRupaRates_eq_closed_form`,
  `theorem1_uniform_prob_interior_closed_form`: exact reduction to the closed-form formula in
  the interior regime and under uniform per-relay request probabilities.
- `Papers.arxiv_2012_14323.optAFOCUP`, `optAFOCUP_mono_userRate`, `optAFOCUP_anti_serverRate`,
  `weightedRupaObj_mono_userRate`, `weightedRupaObj_anti_serverRate`: optimal-value comparative
  statics in user and server update rates.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section III.C (, –) & Appendix A:
  `weightedRupaRates`, `unweightedRupaRates`, `sum_weightedRupaRates_eq_relayBudget`,
  `sum_unweightedRupaRates_eq_relayBudget`, `theorem1_weighted_upper_bound`,
  `optAFOCUP_le_optRelaxedAFOCUP`, `unweightedRupaRates_eq_closed_form`,
  `theorem1_uniform_prob_interior_closed_form`, `afocupObj_le_linear_relaxation`.
- Section IV (Tables III–IV, Figs. 5–6) & Section V:
  `optAFOCUP_mono_userRate`, `optAFOCUP_anti_serverRate`, `weightedRupaObj_mono_userRate`,
  `weightedRupaObj_anti_serverRate`.

## Formalization Notes

See `README.md#formalization-notes` (items 1–3) and counterexamples in `Counterexamples.lean`:
active-set pruning is required outside the interior regime, probability weighting
(`weightedRupaRates`) is required when per-file request probabilities on a relay are nonuniform,
and the resulting water-filling freshness coefficients depend nonlinearly on the cache scheme `x`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2012_14323

/-! ### 1. Per-Relay RUPA Allocations and Continuous Relaxation Upper Bound -/

section Theorem1

variable {ιR ιU ιF : Type*} [Fintype ιR] [Fintype ιU] [Fintype ιF]

/-- Set of files cached at relay `k` under file-to-relay assignment `a`. -/
def relayFileSet (_N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) : Finset ιF :=
  Finset.univ.filter (fun f ↦ a f = k)

/-- Unfolding formula for `relayFileSet`. -/
theorem relayFileSet_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) :
    relayFileSet N a k = Finset.univ.filter (fun f ↦ a f = k) := by rfl

/-- Membership characterization for `relayFileSet`. -/
@[simp, grind =]
theorem mem_relayFileSet_iff (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) :
    f ∈ relayFileSet N a k ↔ a f = k := by
  simp [relayFileSet_def]

/-- Probability- and user-rate-weighted water-filling coefficient
$c_{k, f} = p_{r_k, u_f} p_{u_f, f} \frac{\lambda_{u_f, f}}{\lambda_{u_f, f} + \lambda_{r_0, f}}$
for file `f` at relay `k`. -/
def weightedRupaWeight (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (k : ιR) (f : ιF) : ℝ :=
  N.relayPref (N.owner f) k * N.userFileProb (N.owner f) f *
    userUpdateFactor (N.userRate f) (N.serverRate f)

/-- Unfolding formula for `weightedRupaWeight`. -/
theorem weightedRupaWeight_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (k : ιR) (f : ιF) :
    weightedRupaWeight N k f =
      N.relayPref (N.owner f) k * N.userFileProb (N.owner f) f *
        userUpdateFactor (N.userRate f) (N.serverRate f) := by rfl

/-- Every `weightedRupaWeight` is nonnegative. -/
theorem weightedRupaWeight_nonneg (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (k : ιR) (f : ιF) :
    0 ≤ weightedRupaWeight N k f := by
  rw [weightedRupaWeight_def]
  exact mul_nonneg (mul_nonneg ((N.relayPref_dist (N.owner f)).nonneg k)
    (N.userFileProb_nonneg (N.owner f) f))
    (userUpdateFactor_nonneg (N.userRate_nonneg f) (N.serverRate_pos f))

/-- Probability-weighted continuous RUPA update rate allocation for a given assignment `a`. -/
def weightedRupaRates (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) : ℝ :=
  if h : a f = k then
    rupa (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
         (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
         (N.relayBudget k) ⟨f, h⟩
  else 0

/-- Unfolding formula for `weightedRupaRates`. -/
theorem weightedRupaRates_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) :
    weightedRupaRates N a k f =
      if h : a f = k then
        rupa (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
             (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
             (N.relayBudget k) ⟨f, h⟩
      else 0 := by rfl

/-- Unweighted continuous RUPA update rate allocation using user-update factors
$\mu_f = \frac{\lambda_{u_f, f}}{\lambda_{u_f, f} + \lambda_{r_0, f}}$ without request-probability
weights, for a given assignment `a`. -/
def unweightedRupaRates (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) : ℝ :=
  if h : a f = k then
    rupa (fun j : {g : ιF // a g = k} ↦ userUpdateFactor (N.userRate j.1) (N.serverRate j.1))
         (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
         (N.relayBudget k) ⟨f, h⟩
  else 0

/-- Unfolding formula for `unweightedRupaRates`. -/
theorem unweightedRupaRates_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) :
    unweightedRupaRates N a k f =
      if h : a f = k then
        rupa (fun j : {g : ιF // a g = k} ↦ userUpdateFactor (N.userRate j.1) (N.serverRate j.1))
             (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
             (N.relayBudget k) ⟨f, h⟩
      else 0 := by rfl

/-- Every coordinate of `weightedRupaRates` is nonnegative. -/
theorem weightedRupaRates_nonneg (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) :
    0 ≤ weightedRupaRates N a k f := by
  rw [weightedRupaRates_def]
  split_ifs with h
  · have hbf := rupa_isBudgetFeasible (N.relayBudget_nonneg k)
      (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight_nonneg N k j.1)
      (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1)
    exact (isBudgetFeasible_iff.mp hbf).1 ⟨f, h⟩
  · exact le_rfl

/-- Every coordinate of `unweightedRupaRates` is nonnegative. -/
theorem unweightedRupaRates_nonneg (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) (f : ιF) :
    0 ≤ unweightedRupaRates N a k f := by
  rw [unweightedRupaRates_def]
  split_ifs with h
  · have hbf := rupa_isBudgetFeasible (N.relayBudget_nonneg k)
      (fun j : {g : ιF // a g = k} ↦
        userUpdateFactor_nonneg (N.userRate_nonneg j.1) (N.serverRate_pos j.1))
      (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1)
    exact (isBudgetFeasible_iff.mp hbf).1 ⟨f, h⟩
  · exact le_rfl

private lemma sum_subtype_eq_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ j : Subtype p, f j.1 = ∑ a ∈ Finset.univ.filter p, f a :=
  Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- `weightedRupaRates N a` satisfies the continuous relay update-rate budget constraints
for `x = schemeOfAssign N a`. -/
theorem isBudgetFeasibleRates_weightedRupaRates (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) :
    N.IsBudgetFeasibleRates (N.schemeOfAssign a) (weightedRupaRates N a) := by
  rw [N.isBudgetFeasibleRates_schemeOfAssign_iff]
  refine ⟨fun k f ↦ weightedRupaRates_nonneg N a k f, fun k ↦ ?_⟩
  have hsub :
      ∑ f ∈ Finset.univ.filter (fun f ↦ a f = k), weightedRupaRates N a k f =
        ∑ j : {g : ιF // a g = k},
          rupa (fun i : {g : ιF // a g = k} ↦ weightedRupaWeight N k i.1)
               (fun i : {g : ιF // a g = k} ↦ N.serverRate i.1)
               (N.relayBudget k) j := by
    rw [← sum_subtype_eq_filter (fun f ↦ a f = k) (fun f ↦ weightedRupaRates N a k f)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [weightedRupaRates_def, j.2]
  rw [hsub]
  have hbf := rupa_isBudgetFeasible (N.relayBudget_nonneg k)
    (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight_nonneg N k j.1)
    (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1)
  exact (isBudgetFeasible_iff.mp hbf).2

/-- `unweightedRupaRates N a` satisfies the continuous relay update-rate budget constraints
for `x = schemeOfAssign N a`. -/
theorem isBudgetFeasibleRates_unweightedRupaRates (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) :
    N.IsBudgetFeasibleRates (N.schemeOfAssign a) (unweightedRupaRates N a) := by
  rw [N.isBudgetFeasibleRates_schemeOfAssign_iff]
  refine ⟨fun k f ↦ unweightedRupaRates_nonneg N a k f, fun k ↦ ?_⟩
  have hsub :
      ∑ f ∈ Finset.univ.filter (fun f ↦ a f = k), unweightedRupaRates N a k f =
        ∑ j : {g : ιF // a g = k},
          rupa (fun i : {g : ιF // a g = k} ↦
                 userUpdateFactor (N.userRate i.1) (N.serverRate i.1))
               (fun i : {g : ιF // a g = k} ↦ N.serverRate i.1)
               (N.relayBudget k) j := by
    rw [← sum_subtype_eq_filter (fun f ↦ a f = k) (fun f ↦ unweightedRupaRates N a k f)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [unweightedRupaRates_def, j.2]
  rw [hsub]
  have hbf := rupa_isBudgetFeasible (N.relayBudget_nonneg k)
    (fun j : {g : ιF // a g = k} ↦
      userUpdateFactor_nonneg (N.userRate_nonneg j.1) (N.serverRate_pos j.1))
    (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1)
  exact (isBudgetFeasible_iff.mp hbf).2

/-- When at least one file cached at relay `k` has strictly positive `weightedRupaWeight`,
`weightedRupaRates` saturates relay `k`'s total update rate budget `N.relayBudget k`. -/
theorem sum_weightedRupaRates_eq_relayBudget (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (k : ιR)
    (hpos : ∃ f ∈ relayFileSet N a k, 0 < weightedRupaWeight N k f) :
    ∑ f ∈ relayFileSet N a k, weightedRupaRates N a k f = N.relayBudget k := by
  rcases hpos with ⟨f₀, hf₀, hw₀⟩
  have hfk₀ : a f₀ = k := (mem_relayFileSet_iff N a k f₀).mp hf₀
  rw [relayFileSet_def, ← sum_subtype_eq_filter (fun f ↦ a f = k)
    (fun f ↦ weightedRupaRates N a k f)]
  have hcongr :
      ∑ j : {g : ιF // a g = k}, weightedRupaRates N a k j.1 =
        ∑ j : {g : ιF // a g = k},
          rupa (fun i : {g : ιF // a g = k} ↦ weightedRupaWeight N k i.1)
               (fun i : {g : ιF // a g = k} ↦ N.serverRate i.1)
               (N.relayBudget k) j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [weightedRupaRates_def, j.2]
  rw [hcongr]
  exact rupa_sum_eq_of_exists_pos (N.relayBudget_nonneg k)
    (fun j ↦ weightedRupaWeight_nonneg N k j.1)
    (fun j ↦ N.serverRate_pos j.1) ⟨⟨f₀, hfk₀⟩, hw₀⟩

/-- When at least one file cached at relay `k` has strictly positive user update rate,
`unweightedRupaRates` saturates relay `k`'s total update rate budget `N.relayBudget k`. -/
theorem sum_unweightedRupaRates_eq_relayBudget (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιR] (a : ιF → ιR) (k : ιR)
    (hpos : ∃ f ∈ relayFileSet N a k, 0 < N.userRate f) :
    ∑ f ∈ relayFileSet N a k, unweightedRupaRates N a k f = N.relayBudget k := by
  rcases hpos with ⟨f₀, hf₀, hu₀⟩
  have hfk₀ : a f₀ = k := (mem_relayFileSet_iff N a k f₀).mp hf₀
  rw [relayFileSet_def, ← sum_subtype_eq_filter (fun f ↦ a f = k)
    (fun f ↦ unweightedRupaRates N a k f)]
  have hcongr :
      ∑ j : {g : ιF // a g = k}, unweightedRupaRates N a k j.1 =
        ∑ j : {g : ιF // a g = k},
          rupa (fun i : {g : ιF // a g = k} ↦
                 userUpdateFactor (N.userRate i.1) (N.serverRate i.1))
               (fun i : {g : ιF // a g = k} ↦ N.serverRate i.1)
               (N.relayBudget k) j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [unweightedRupaRates_def, j.2]
  rw [hcongr]
  exact rupa_sum_eq_of_exists_pos (N.relayBudget_nonneg k)
    (fun j ↦ userUpdateFactor_nonneg (N.userRate_nonneg j.1) (N.serverRate_pos j.1))
    (fun j ↦ N.serverRate_pos j.1)
    ⟨⟨f₀, hfk₀⟩, userUpdateFactor_pos hu₀ (N.serverRate_pos f₀)⟩

/-- Decomposition of `N.afocupObj (N.schemeOfAssign a) lam` into a sum of per-relay
water-filling objectives `allocObjective`. -/
theorem afocupObj_schemeOfAssign_eq_sum_relays (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (lam : ιR → ιF → ℝ) :
    N.afocupObj (N.schemeOfAssign a) lam =
      ((Fintype.card ιU : ℝ))⁻¹ *
        ∑ k : ιR,
          allocObjective
            (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
            (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
            (fun j : {g : ιF // a g = k} ↦ lam k j.1) := by
  rw [N.afocupObj_schemeOfAssign]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [allocObjective_def, sum_subtype_eq_filter (fun f ↦ a f = k)
    (fun f ↦ weightedRupaWeight N k f * (lam k f / (lam k f + N.serverRate f)))]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfk : a f = k := (Finset.mem_filter.mp hf).2
  rw [hfk, weightedRupaWeight_def, pairFreshness_eq_mul, relayUpdateFactor_def]
  ring

/-- Fixed-assignment continuous relaxation upper bound: for any assignment `a : ιF → ιR` and any
continuous budget-feasible rate allocation `lam`, `weightedRupaRates N a` achieves at least the
objective value of `lam`. -/
theorem theorem1_weighted_upper_bound_of_assign (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) {lam : ιR → ιF → ℝ}
    (hlam : N.IsBudgetFeasibleRates (N.schemeOfAssign a) lam) :
    N.afocupObj (N.schemeOfAssign a) lam ≤
      N.afocupObj (N.schemeOfAssign a) (weightedRupaRates N a) := by
  rw [N.isBudgetFeasibleRates_schemeOfAssign_iff] at hlam
  rw [afocupObj_schemeOfAssign_eq_sum_relays, afocupObj_schemeOfAssign_eq_sum_relays]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  have hfeas_k : IsBudgetFeasible (N.relayBudget k)
      (fun j : {g : ιF // a g = k} ↦ lam k j.1) := by
    rw [isBudgetFeasible_iff]
    refine ⟨fun j ↦ hlam.1 k j.1, ?_⟩
    rw [sum_subtype_eq_filter (fun f ↦ a f = k) (fun f ↦ lam k f)]
    exact hlam.2 k
  have hmax := rupa_isGlobalMax (N.relayBudget_nonneg k)
    (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight_nonneg N k j.1)
    (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1) hfeas_k
  have heq_rhs :
      allocObjective
        (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
        (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
        (fun j : {g : ιF // a g = k} ↦ weightedRupaRates N a k j.1) =
      allocObjective
        (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
        (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
        (rupa (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1)
              (fun j : {g : ιF // a g = k} ↦ N.serverRate j.1)
              (N.relayBudget k)) := by
    rw [allocObjective_def, allocObjective_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [weightedRupaRates_def, j.2]
  rw [heq_rhs]
  exact hmax

/-- Global continuous relaxation upper bound for AFOCUP: every feasible integer solution `(x, lam)`
has `x = schemeOfAssign N a` for a capacity-feasible assignment `a`, and its objective is bounded
above by the continuous probability-weighted RUPA value `N.afocupObj x (weightedRupaRates N a)`. -/
theorem theorem1_weighted_upper_bound (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR]
    {x : ιR → ιU → ιF → ℝ} {lam : ιR → ιF → ℕ}
    (hfeas : N.IsAFOCUPFeasible x lam) :
    ∃ a : ιF → ιR,
      N.IsCapacityFeasible a ∧
      x = N.schemeOfAssign a ∧
      N.IsBudgetFeasibleRates x (weightedRupaRates N a) ∧
      N.afocupObj x (fun k f ↦ (lam k f : ℝ)) ≤ N.afocupObj x (weightedRupaRates N a) := by
  rw [CacheNetwork.isAFOCUPFeasible_def] at hfeas
  obtain ⟨a, hcap, rfl⟩ := N.exists_assign_eq_of_isBinaryScheme hfeas.1
  refine ⟨a, hcap, rfl, isBudgetFeasibleRates_weightedRupaRates N a, ?_⟩
  exact theorem1_weighted_upper_bound_of_assign N a hfeas.2

/-! ### 2. Uniform-Probability Invariance and Interior Closed Form -/

/-- When the per-file request probability product $p_{r_k, u_g} p_{u_g, g} = p_0 > 0$ is uniform
across all files `g` cached at relay `k`, `weightedRupaRates` coincides with
`unweightedRupaRates` on relay `k`. -/
theorem weightedRupaRates_eq_unweightedRupaRates_of_uniform_prob
    (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR]
    (a : ιF → ιR) (k : ιR) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hunif : ∀ g ∈ relayFileSet N a k,
      N.relayPref (N.owner g) k * N.userFileProb (N.owner g) g = p₀)
    (f : ιF) :
    weightedRupaRates N a k f = unweightedRupaRates N a k f := by
  rw [weightedRupaRates_def, unweightedRupaRates_def]
  split_ifs with hfk
  · have hc_eq :
        (fun j : {g : ιF // a g = k} ↦ weightedRupaWeight N k j.1) =
          fun j : {g : ιF // a g = k} ↦
            p₀ * userUpdateFactor (N.userRate j.1) (N.serverRate j.1) := by
      ext j
      rw [weightedRupaWeight_def, hunif j.1 ((mem_relayFileSet_iff N a k j.1).mpr j.2)]
    rw [hc_eq, rupa_const_mul_eq hp₀]
  · rfl

private lemma userUpdateFactor_mul_serverRate {u s : ℝ} :
    userUpdateFactor u s * s = (u * s) / (u + s) := by
  rw [userUpdateFactor_def, div_mul_eq_mul_div]

/-- Exact closed-form evaluation of `unweightedRupaRates` on relay `k` when every assigned file `g`
satisfies the strict interior water-filling positivity condition. -/
theorem unweightedRupaRates_eq_closed_form (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιR] (a : ιF → ιR) (k : ιR)
    (hint : ∀ g ∈ relayFileSet N a k,
      ((∑ r ∈ relayFileSet N a k,
          Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r))) /
        (N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r)) ^ 2 <
        userUpdateFactor (N.userRate g) (N.serverRate g) / N.serverRate g)
    {f : ιF} (hf : f ∈ relayFileSet N a k) :
    unweightedRupaRates N a k f =
      max (((N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r) /
            (∑ r ∈ relayFileSet N a k,
              Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)))) *
           Real.sqrt ((N.userRate f * N.serverRate f) / (N.userRate f + N.serverRate f)) -
           N.serverRate f) 0 := by
  have hfk : a f = k := (mem_relayFileSet_iff N a k f).mp hf
  have hne : Nonempty {g : ιF // a g = k} := ⟨⟨f, hfk⟩⟩
  have hsum_sqrt :
      ∑ j : {g : ιF // a g = k},
          Real.sqrt (userUpdateFactor (N.userRate j.1) (N.serverRate j.1) * N.serverRate j.1) =
        ∑ r ∈ relayFileSet N a k,
          Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)) := by
    simp_rw [userUpdateFactor_mul_serverRate]
    exact (Finset.sum_subtype (relayFileSet N a k) (fun g ↦ by simp)
      (fun r ↦ Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)))).symm
  have hsum_rate :
      ∑ j : {g : ιF // a g = k}, N.serverRate j.1 =
        ∑ r ∈ relayFileSet N a k, N.serverRate r :=
    (Finset.sum_subtype (relayFileSet N a k) (fun g ↦ by simp) N.serverRate).symm
  have hint_sub : ∀ j : {g : ιF // a g = k},
      ((∑ i : {g : ιF // a g = k},
          Real.sqrt (userUpdateFactor (N.userRate i.1) (N.serverRate i.1) * N.serverRate i.1)) /
        (N.relayBudget k + ∑ i : {g : ιF // a g = k}, N.serverRate i.1)) ^ 2 <
        userUpdateFactor (N.userRate j.1) (N.serverRate j.1) / N.serverRate j.1 := by
    intro j
    rw [hsum_sqrt, hsum_rate]
    exact hint j.1 ((mem_relayFileSet_iff N a k j.1).mpr j.2)
  have hval := rupa_closed_form_of_interior (N.relayBudget_nonneg k)
    (fun j : {g : ιF // a g = k} ↦
      userUpdateFactor_nonneg (N.userRate_nonneg j.1) (N.serverRate_pos j.1))
    (fun j : {g : ιF // a g = k} ↦ N.serverRate_pos j.1)
    hint_sub ⟨f, hfk⟩
  rw [hsum_sqrt, hsum_rate, userUpdateFactor_mul_serverRate] at hval
  have hunw :
      unweightedRupaRates N a k f =
        ((N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r) /
          (∑ r ∈ relayFileSet N a k,
            Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)))) *
         Real.sqrt ((N.userRate f * N.serverRate f) / (N.userRate f + N.serverRate f)) -
         N.serverRate f := by
    rw [unweightedRupaRates_def]
    simp only [hfk, ↓reduceDIte]
    exact hval
  have hnn : 0 ≤ unweightedRupaRates N a k f := unweightedRupaRates_nonneg N a k f
  rw [hunw] at hnn ⊢
  exact (max_eq_left hnn).symm

/-- Exact special-case closed form: when per-file request probability weights
$p_{r_k, u_g} p_{u_g, g} = p_0 > 0$ are uniform across `relayFileSet N a k` and every assigned
file satisfies the interior water-filling positivity condition, both `weightedRupaRates` and
`unweightedRupaRates` coincide with the one-shot closed-form water-filling formula. -/
theorem theorem1_uniform_prob_interior_closed_form (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (k : ιR)
    {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hunif : ∀ g ∈ relayFileSet N a k,
      N.relayPref (N.owner g) k * N.userFileProb (N.owner g) g = p₀)
    (hint : ∀ g ∈ relayFileSet N a k,
      ((∑ r ∈ relayFileSet N a k,
          Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r))) /
        (N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r)) ^ 2 <
        userUpdateFactor (N.userRate g) (N.serverRate g) / N.serverRate g)
    {f : ιF} (hf : f ∈ relayFileSet N a k) :
    weightedRupaRates N a k f =
      max (((N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r) /
            (∑ r ∈ relayFileSet N a k,
              Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)))) *
           Real.sqrt ((N.userRate f * N.serverRate f) / (N.userRate f + N.serverRate f)) -
           N.serverRate f) 0 ∧
    unweightedRupaRates N a k f =
      max (((N.relayBudget k + ∑ r ∈ relayFileSet N a k, N.serverRate r) /
            (∑ r ∈ relayFileSet N a k,
              Real.sqrt ((N.userRate r * N.serverRate r) / (N.userRate r + N.serverRate r)))) *
           Real.sqrt ((N.userRate f * N.serverRate f) / (N.userRate f + N.serverRate f)) -
           N.serverRate f) 0 := by
  have hunw := unweightedRupaRates_eq_closed_form N a k hint hf
  rw [weightedRupaRates_eq_unweightedRupaRates_of_uniform_prob N a k hp₀ hunif f, hunw]
  exact ⟨rfl, rfl⟩

end Theorem1

/-! ### 3. Linear Relaxation Bound, Global Extrema, and Rate Monotonicity -/

section LinearRelaxationAndMonotonicity

variable {ιR ιU ιF : Type*} [Fintype ιR] [Fintype ιU] [Fintype ιF]

/-- Constant-coefficient 0-1 integer linear programming upper bound obtained by relaxing each
relay's joint update-rate sum constraint to the per-file bound $\lambda_{r_k, f_j} \le G_k$. -/
theorem afocupObj_le_linear_relaxation (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {x : ιR → ιU → ιF → ℝ} {lam : ιR → ιF → ℕ}
    (hfeas : N.IsAFOCUPFeasible x lam) :
    N.afocupObj x (fun k f ↦ (lam k f : ℝ)) ≤
      N.afocupObj x (fun k _ ↦ N.relayBudget k) := by
  rw [CacheNetwork.isAFOCUPFeasible_def, CacheNetwork.isBinaryScheme_def,
    CacheNetwork.isBudgetFeasibleRates_def] at hfeas
  obtain ⟨⟨hbin, _, _, _, _⟩, hbud⟩ := hfeas
  have hx_nn : ∀ (k : ιR) (v : ιU) (g : ιF), g ∈ N.userFiles v → 0 ≤ x k v g := by
    intro k v g hg
    rcases hbin k v g hg with h0 | h1 <;> linarith
  rw [CacheNetwork.afocupObj_def, CacheNetwork.afocupObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
  refine Finset.sum_le_sum fun f hf ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (N.userFileProb_nonneg u f)
  rcases hbin k u f hf with hx0 | hx1
  · simp [hx0]
  · rw [hx1, mul_one, mul_one]
    have hle_G : (lam k f : ℝ) ≤ N.relayBudget k := by
      have h1 : (lam k f : ℝ) * x k u f ≤
          ∑ g ∈ N.userFiles u, (lam k g : ℝ) * x k u g :=
        Finset.single_le_sum
          (fun g hg ↦ mul_nonneg (Nat.cast_nonneg _) (hx_nn k u g hg)) hf
      have h2 : ∑ g ∈ N.userFiles u, (lam k g : ℝ) * x k u g ≤
          ∑ v : ιU, ∑ g ∈ N.userFiles v, (lam k g : ℝ) * x k v g :=
        Finset.single_le_sum
          (f := fun v : ιU ↦ ∑ g ∈ N.userFiles v, (lam k g : ℝ) * x k v g)
          (fun v _ ↦ Finset.sum_nonneg fun g hg ↦ mul_nonneg (Nat.cast_nonneg _) (hx_nn k v g hg))
          (Finset.mem_univ u)
      have h3 := hbud.2 k
      rw [hx1, mul_one] at h1
      linarith
    exact mul_le_mul_of_nonneg_left
      (mono_pairFreshness_relay (N.userRate_nonneg f) (N.serverRate_pos f)
        (Nat.cast_nonneg _) hle_G)
      ((N.relayPref_dist u).nonneg k)

/-- Set of achievable AFOCUP objective values over all feasible integer solutions `(x, lam)`. -/
def feasibleAFOCUPValues (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] : Set ℝ :=
  {v : ℝ | ∃ (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℕ),
    N.IsAFOCUPFeasible x lam ∧ v = N.afocupObj x (fun k f ↦ (lam k f : ℝ))}

/-- Unfolding formula for `feasibleAFOCUPValues`. -/
theorem feasibleAFOCUPValues_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] :
    feasibleAFOCUPValues N =
      {v : ℝ | ∃ (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℕ),
        N.IsAFOCUPFeasible x lam ∧ v = N.afocupObj x (fun k f ↦ (lam k f : ℝ))} := by rfl

private lemma afocupObj_le_one_of_isBinaryScheme (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    {x : ιR → ιU → ιF → ℝ} (hx : N.IsBinaryScheme x)
    {lam : ιR → ιF → ℝ} (hlam : ∀ k f, 0 ≤ lam k f) :
    N.afocupObj x lam ≤ 1 := by
  have : Nonempty ιU := N.nonempty_users
  rw [CacheNetwork.isBinaryScheme_def] at hx
  obtain ⟨hbin, _, _, _, _⟩ := hx
  rw [CacheNetwork.afocupObj_def]
  have hcard : 0 < (Fintype.card ιU : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hcard, mul_one]
  have hu : ∀ u : ιU,
      ∑ f ∈ N.userFiles u, N.userFileProb u f *
        ∑ k : ιR, N.relayPref u k *
          pairFreshness (N.userRate f) (N.serverRate f) (lam k f) * x k u f ≤ 1 := by
    intro u
    calc
      ∑ f ∈ N.userFiles u, N.userFileProb u f *
          ∑ k : ιR, N.relayPref u k *
            pairFreshness (N.userRate f) (N.serverRate f) (lam k f) * x k u f
        ≤ ∑ f ∈ N.userFiles u, N.userFileProb u f * 1 := by
          refine Finset.sum_le_sum fun f hf ↦
            mul_le_mul_of_nonneg_left ?_ (N.userFileProb_nonneg u f)
          calc
            ∑ k : ιR, N.relayPref u k *
                pairFreshness (N.userRate f) (N.serverRate f) (lam k f) * x k u f
              ≤ ∑ k : ιR, N.relayPref u k * 1 * 1 := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hx_le : x k u f ≤ 1 := by
                  rcases hbin k u f hf with h0 | h1 <;> linarith
                have hx_nn : 0 ≤ x k u f := by
                  rcases hbin k u f hf with h0 | h1 <;> linarith
                have hpf_le :
                    pairFreshness (N.userRate f) (N.serverRate f) (lam k f) ≤ 1 :=
                  (pairFreshness_lt_one (N.userRate_nonneg f)
                    (N.serverRate_pos f) (hlam k f)).le
                have h1 : N.relayPref u k *
                    pairFreshness (N.userRate f) (N.serverRate f) (lam k f) ≤
                    N.relayPref u k * 1 :=
                  mul_le_mul_of_nonneg_left hpf_le ((N.relayPref_dist u).nonneg k)
                exact mul_le_mul h1 hx_le hx_nn
                  (mul_nonneg ((N.relayPref_dist u).nonneg k) zero_le_one)
            _ = ∑ k : ιR, N.relayPref u k := by simp
            _ = 1 := (N.relayPref_dist u).sum_eq_one
      _ = ∑ f ∈ N.userFiles u, N.userFileProb u f := by simp
      _ = 1 := N.sum_userFileProb_userFiles u
  calc
    ∑ u : ιU, ∑ f ∈ N.userFiles u, N.userFileProb u f *
        ∑ k : ιR, N.relayPref u k *
          pairFreshness (N.userRate f) (N.serverRate f) (lam k f) * x k u f
      ≤ ∑ _u : ιU, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hu u
    _ = (Fintype.card ιU : ℝ) := by simp

/-- Every achievable AFOCUP objective value is bounded above by `1`. -/
theorem bddAbove_feasibleAFOCUPValues (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] :
    BddAbove (feasibleAFOCUPValues N) := by
  refine ⟨1, ?_⟩
  rintro v ⟨x, lam, hfeas, rfl⟩
  rw [CacheNetwork.isAFOCUPFeasible_def] at hfeas
  exact afocupObj_le_one_of_isBinaryScheme N hfeas.1 (fun _ _ ↦ Nat.cast_nonneg _)

/-- Global optimal objective value of the integer AFOCUP problem. -/
def optAFOCUP (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] : ℝ :=
  sSup (feasibleAFOCUPValues N)

/-- Unfolding formula for `optAFOCUP`. -/
theorem optAFOCUP_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] :
    optAFOCUP N = sSup (feasibleAFOCUPValues N) := by rfl

/-- Set of relaxed continuous water-filling objective values over all binary cache schemes `x`. -/
def relaxedAFOCUPValues (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR] : Set ℝ :=
  {v : ℝ | ∃ a : ιF → ιR, N.IsCapacityFeasible a ∧
    v = N.afocupObj (N.schemeOfAssign a) (weightedRupaRates N a)}

/-- Unfolding formula for `relaxedAFOCUPValues`. -/
theorem relaxedAFOCUPValues_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR] :
    relaxedAFOCUPValues N =
      {v : ℝ | ∃ a : ιF → ιR, N.IsCapacityFeasible a ∧
        v = N.afocupObj (N.schemeOfAssign a) (weightedRupaRates N a)} := by rfl

/-- Every relaxed continuous water-filling objective value is bounded above by `1`. -/
theorem bddAbove_relaxedAFOCUPValues (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] :
    BddAbove (relaxedAFOCUPValues N) := by
  refine ⟨1, ?_⟩
  rintro v ⟨a, hcap, rfl⟩
  exact afocupObj_le_one_of_isBinaryScheme N
    ((N.isBinaryScheme_schemeOfAssign_iff a).mpr hcap)
    (fun k f ↦ weightedRupaRates_nonneg N a k f)

/-- Optimal value of the continuous water-filling relaxed cache placement problem over all
capacity-feasible binary schemes. -/
def optRelaxedAFOCUP (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR] : ℝ :=
  sSup (relaxedAFOCUPValues N)

/-- Unfolding formula for `optRelaxedAFOCUP`. -/
theorem optRelaxedAFOCUP_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU] [DecidableEq ιR] :
    optRelaxedAFOCUP N = sSup (relaxedAFOCUPValues N) := by rfl

/-- Global upper-bound theorem: whenever AFOCUP admits a feasible solution, its optimal integer
value `optAFOCUP N` is bounded above by the optimal continuous water-filling relaxation value
`optRelaxedAFOCUP N`. -/
theorem optAFOCUP_le_optRelaxedAFOCUP (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR]
    (hfeas : ∃ x lam, N.IsAFOCUPFeasible x lam) :
    optAFOCUP N ≤ optRelaxedAFOCUP N := by
  have hne : (feasibleAFOCUPValues N).Nonempty := by
    rcases hfeas with ⟨x, lam, h⟩
    exact ⟨_, x, lam, h, rfl⟩
  rw [optAFOCUP_def, optRelaxedAFOCUP_def]
  refine csSup_le hne ?_
  rintro v ⟨x, lam, h, rfl⟩
  obtain ⟨a, hcap, rfl, _, hle⟩ := theorem1_weighted_upper_bound N h
  exact hle.trans (le_csSup (bddAbove_relaxedAFOCUPValues N) ⟨a, hcap, rfl⟩)

/-- For any fixed assignment `a`, the relaxed probability-weighted RUPA objective is monotone
nondecreasing in user update rates. -/
theorem weightedRupaObj_mono_userRate (N₁ N₂ : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR]
    (howner : N₁.owner = N₂.owner) (hs : N₁.serverRate = N₂.serverRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.userRate f ≤ N₂.userRate f) (a : ιF → ιR) :
    N₁.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₁ a) ≤
      N₂.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₂ a) := by
  have hsch : N₁.schemeOfAssign a = N₂.schemeOfAssign a := by
    ext k u f
    simp [howner]
  have hnn_sch : ∀ k u f, 0 ≤ N₁.schemeOfAssign a k u f := fun k u f ↦ by
    by_cases h : N₁.owner f = u ∧ a f = k <;> simp [h]
  have hbud₂ : N₂.IsBudgetFeasibleRates (N₂.schemeOfAssign a) (weightedRupaRates N₁ a) := by
    have hb₁ := (N₁.isBudgetFeasibleRates_schemeOfAssign_iff a (weightedRupaRates N₁ a)).mp
      (isBudgetFeasibleRates_weightedRupaRates N₁ a)
    rw [N₂.isBudgetFeasibleRates_schemeOfAssign_iff, ← hbud]
    exact hb₁
  calc
    N₁.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₁ a)
      ≤ N₂.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₁ a) :=
        afocupObj_mono_userRate N₁ N₂ howner hs hfp hrp hle hnn_sch
          (fun k f ↦ weightedRupaRates_nonneg N₁ a k f)
    _ = N₂.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₁ a) := by rw [hsch]
    _ ≤ N₂.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₂ a) :=
        theorem1_weighted_upper_bound_of_assign N₂ a hbud₂

/-- For any fixed assignment `a`, the relaxed probability-weighted RUPA objective is monotone
nonincreasing in server update rates. -/
theorem weightedRupaObj_anti_serverRate (N₁ N₂ : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR]
    (howner : N₁.owner = N₂.owner) (hu : N₁.userRate = N₂.userRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.serverRate f ≤ N₂.serverRate f) (a : ιF → ιR) :
    N₂.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₂ a) ≤
      N₁.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₁ a) := by
  have hsch : N₂.schemeOfAssign a = N₁.schemeOfAssign a := by
    ext k u f
    simp [howner]
  have hnn_sch : ∀ k u f, 0 ≤ N₂.schemeOfAssign a k u f := fun k u f ↦ by
    by_cases h : N₂.owner f = u ∧ a f = k <;> simp [h]
  have hbud₁ : N₁.IsBudgetFeasibleRates (N₁.schemeOfAssign a) (weightedRupaRates N₂ a) := by
    have hb₂ := (N₂.isBudgetFeasibleRates_schemeOfAssign_iff a (weightedRupaRates N₂ a)).mp
      (isBudgetFeasibleRates_weightedRupaRates N₂ a)
    rw [N₁.isBudgetFeasibleRates_schemeOfAssign_iff, hbud]
    exact hb₂
  calc
    N₂.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₂ a)
      ≤ N₁.afocupObj (N₂.schemeOfAssign a) (weightedRupaRates N₂ a) :=
        afocupObj_anti_serverRate N₁ N₂ howner hu hfp hrp hle hnn_sch
          (fun k f ↦ weightedRupaRates_nonneg N₂ a k f)
    _ = N₁.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₂ a) := by rw [hsch]
    _ ≤ N₁.afocupObj (N₁.schemeOfAssign a) (weightedRupaRates N₁ a) :=
        theorem1_weighted_upper_bound_of_assign N₁ a hbud₁

/-- The optimal AFOCUP objective value is monotone nondecreasing in user update rates. -/
theorem optAFOCUP_mono_userRate (N₁ N₂ : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (howner : N₁.owner = N₂.owner) (hs : N₁.serverRate = N₂.serverRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hcap : N₁.relayCap = N₂.relayCap) (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.userRate f ≤ N₂.userRate f)
    (hfeas : ∃ x lam, N₁.IsAFOCUPFeasible x lam) :
    optAFOCUP N₁ ≤ optAFOCUP N₂ := by
  have hne : (feasibleAFOCUPValues N₁).Nonempty := by
    rcases hfeas with ⟨x, lam, h⟩
    exact ⟨_, x, lam, h, rfl⟩
  have hfeas_eq : ∀ x lam, N₁.IsAFOCUPFeasible x lam ↔ N₂.IsAFOCUPFeasible x lam := by
    intro x lam
    have hu_files : ∀ u, N₁.userFiles u = N₂.userFiles u := fun u ↦ by
      ext f; simp [CacheNetwork.mem_userFiles_iff, howner]
    have huc : ∀ u, N₁.userFileCount u = N₂.userFileCount u := fun u ↦ by
      simp [CacheNetwork.userFileCount_def, hu_files u]
    rw [CacheNetwork.isAFOCUPFeasible_def, CacheNetwork.isAFOCUPFeasible_def,
      CacheNetwork.isBinaryScheme_def, CacheNetwork.isBinaryScheme_def,
      CacheNetwork.isBudgetFeasibleRates_def, CacheNetwork.isBudgetFeasibleRates_def]
    simp [hu_files, huc, hcap, hbud]
  rw [optAFOCUP_def, optAFOCUP_def]
  refine csSup_le hne ?_
  rintro v ⟨x, lam, h1, rfl⟩
  have h2 : N₂.IsAFOCUPFeasible x lam := (hfeas_eq x lam).mp h1
  rw [CacheNetwork.isAFOCUPFeasible_def, CacheNetwork.isBinaryScheme_def] at h1
  have hx_nn : ∀ k u f, 0 ≤ x k u f := by
    intro k u f
    by_cases hf : f ∈ N₁.userFiles u
    · rcases h1.1.1 k u f hf with h0 | h0 <;> linarith
    · rw [h1.1.2.1 k u f hf]
  calc
    N₁.afocupObj x (fun k f ↦ (lam k f : ℝ))
      ≤ N₂.afocupObj x (fun k f ↦ (lam k f : ℝ)) :=
        afocupObj_mono_userRate N₁ N₂ howner hs hfp hrp hle hx_nn (fun _ _ ↦ Nat.cast_nonneg _)
    _ ≤ sSup (feasibleAFOCUPValues N₂) :=
        le_csSup (bddAbove_feasibleAFOCUPValues N₂) ⟨x, lam, h2, rfl⟩

/-- The optimal AFOCUP objective value is monotone nonincreasing in server update rates. -/
theorem optAFOCUP_anti_serverRate (N₁ N₂ : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (howner : N₁.owner = N₂.owner) (hu : N₁.userRate = N₂.userRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hcap : N₁.relayCap = N₂.relayCap) (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.serverRate f ≤ N₂.serverRate f)
    (hfeas : ∃ x lam, N₂.IsAFOCUPFeasible x lam) :
    optAFOCUP N₂ ≤ optAFOCUP N₁ := by
  have hne : (feasibleAFOCUPValues N₂).Nonempty := by
    rcases hfeas with ⟨x, lam, h⟩
    exact ⟨_, x, lam, h, rfl⟩
  have hfeas_eq : ∀ x lam, N₁.IsAFOCUPFeasible x lam ↔ N₂.IsAFOCUPFeasible x lam := by
    intro x lam
    have hu_files : ∀ u, N₁.userFiles u = N₂.userFiles u := fun u ↦ by
      ext f; simp [CacheNetwork.mem_userFiles_iff, howner]
    have huc : ∀ u, N₁.userFileCount u = N₂.userFileCount u := fun u ↦ by
      simp [CacheNetwork.userFileCount_def, hu_files u]
    rw [CacheNetwork.isAFOCUPFeasible_def, CacheNetwork.isAFOCUPFeasible_def,
      CacheNetwork.isBinaryScheme_def, CacheNetwork.isBinaryScheme_def,
      CacheNetwork.isBudgetFeasibleRates_def, CacheNetwork.isBudgetFeasibleRates_def]
    simp [hu_files, huc, hcap, hbud]
  rw [optAFOCUP_def, optAFOCUP_def]
  refine csSup_le hne ?_
  rintro v ⟨x, lam, h2, rfl⟩
  have h1 : N₁.IsAFOCUPFeasible x lam := (hfeas_eq x lam).mpr h2
  rw [CacheNetwork.isAFOCUPFeasible_def, CacheNetwork.isBinaryScheme_def] at h2
  have hx_nn : ∀ k u f, 0 ≤ x k u f := by
    intro k u f
    by_cases hf : f ∈ N₂.userFiles u
    · rcases h2.1.1 k u f hf with h0 | h0 <;> linarith
    · rw [h2.1.2.1 k u f hf]
  calc
    N₂.afocupObj x (fun k f ↦ (lam k f : ℝ))
      ≤ N₁.afocupObj x (fun k f ↦ (lam k f : ℝ)) :=
        afocupObj_anti_serverRate N₁ N₂ howner hu hfp hrp hle hx_nn (fun _ _ ↦ Nat.cast_nonneg _)
    _ ≤ sSup (feasibleAFOCUPValues N₁) :=
        le_csSup (bddAbove_feasibleAFOCUPValues N₁) ⟨x, lam, h1, rfl⟩

end LinearRelaxationAndMonotonicity

end Papers.arxiv_2012_14323
