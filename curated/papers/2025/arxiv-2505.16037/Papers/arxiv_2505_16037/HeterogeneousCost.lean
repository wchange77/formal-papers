module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asterios Tsiourvas, Wei Sun, Georgia
   Perakis, "Causal LLM Routing: End-to-End Regret Minimization from Observational Data",
   arXiv:2505.16037 (v1), https://arxiv.org/abs/2505.16037v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2505_16037.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing under Heterogeneous Cost Preferences

Formalization of joint cost-preference routing objectives, grid-based inference deployment,
the additive two-model joint router architecture, piecewise-constant optimal routing policies,
affine utility interpolation across adjacent cost intervals, and expressivity characterizations
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_16037.intervalEndpointRegret`: joint interval training regret objective
  averaging empirical regret over endpoints $\lambda_j$ and $\lambda_{j+1}$.
- `Papers.arxiv_2505_16037.deployedGridScores`: inference-time router dispatching exact grid
  models on $\Lambda$ and bracketing interval joint routers between adjacent grid points.
- `Papers.arxiv_2505_16037.additiveJointRouter`,
  `Papers.arxiv_2505_16037.additiveJointRouter_eq_add`: additive two-model joint architecture
  $f(x, \lambda) = L((f_{\lambda_j}(x), f_{\lambda_{j+1}}(x)) + g(\lambda))$ and its additive
  separability into query-only and cost-only score terms.
- `Papers.arxiv_2505_16037.optimalLambdaSet`,
  `Papers.arxiv_2505_16037.optimalPolicyInterval`,
  `Papers.arxiv_2505_16037.measurable_optimalTreatment`,
  `Papers.arxiv_2505_16037.convex_optimalPolicyInterval`,
  `Papers.arxiv_2505_16037.ordConnected_optimalPolicyInterval`,
  `Papers.arxiv_2505_16037.iUnion_optimalPolicyInterval`,
  `Papers.arxiv_2505_16037.pairwiseDisjoint_optimalPolicyInterval`: measurability, convexity,
  order-connected interval structure, and disjoint partition of $[0, \infty)$ by optimal-treatment
  fibers.
- `Papers.arxiv_2505_16037.intervalWeight`,
  `Papers.arxiv_2505_16037.costAwareUtility_eq_intervalWeight_comb`,
  `Papers.arxiv_2505_16037.twoModelInterpolator`,
  `Papers.arxiv_2505_16037.twoModelInterpolator_eq_costAwareUtility`: affine closure of
  cost-aware utility and exact two-model reconstruction with uniform error stability.
- `Papers.arxiv_2505_16037.errata_prop3_interval_count_gt_card_sub_one`,
  `Papers.arxiv_2505_16037.errata_prop5_general_cost_impossibility`,
  `Papers.arxiv_2505_16037.errata_prop5_arbitrary_g_zero_impossibility`: Euclidean-query
  counterexamples for the interval-count bound $|\mathcal{T}| - 1$ and unconditional
  additive-architecture expressivity.
- `Papers.arxiv_2505_16037.exists_additiveJointRouter_of_separable_cost`,
  `Papers.arxiv_2505_16037.exists_additiveJointRouter_fixed_query`,
  `Papers.arxiv_2505_16037.twoModelInterpolator_tempSoftmax_optimal_iff`,
  `Papers.arxiv_2505_16037.deployedGridScores_optimal_everywhere`,
  `Papers.arxiv_2505_16037.concrete_three_tier_grid_zero_regret`: sharp positive expressivity
  repairs, end-to-end zero-regret grid deployment guarantees, and concrete three-tier multi-model
  routing instantiation.

## Source correspondence

In `neurips_2024.tex` (`arXiv:2505.16037v1`):
- Section 3.1 (Interval-Conditioned Joint Router, lines 418–448): `intervalEndpointRegret`,
  `deployedGridScores`, `deployedGridScores_at_grid`, `deployedGridScores_at_interval`.
- Section 3.2 (lines 451–468): `additiveJointRouter`, `additiveJointRouter_eq_add`.
- Section 3.3, Proposition 3 (Piecewise Constant Optimal Policy) & Appendix A (lines 475–482,
  876–886): `optimalLambdaSet`, `optimalPolicyInterval`, `convex_optimalLambdaSet`,
  `ordConnected_optimalLambdaSet`, `optimalTreatment_eq_iff`, `measurable_optimalTreatment`,
  `convex_optimalPolicyInterval`, `ordConnected_optimalPolicyInterval`,
  `iUnion_optimalPolicyInterval`, `pairwiseDisjoint_optimalPolicyInterval`,
  `card_nonempty_optimalPolicyInterval_le`.
- Section 3.3, Proposition 4 (Affine Closure of Utility Function) & Appendix A (lines 488–495,
  888–917): `intervalWeight`, `intervalWeight_mul_add_one_sub_mul`,
  `costAwareUtility_eq_intervalWeight_comb`, `costAwareUtility_convex_comb_endpoints`.
- Section 3.3, Corollary 1 (Sufficiency of Two Models per Interval) & Appendix A (lines 516–519,
  919–925): `twoModelInterpolator`, `twoModelInterpolator_eq_costAwareUtility`,
  `abs_twoModelInterpolator_sub_costAwareUtility_le`.
- Section 3.3, Proposition 5 (Expressivity of Additive Two-Model Joint Architecture) & Appendix A
  (lines 520–527, 927–940): `exists_additiveJointRouter_of_separable_cost`,
  `exists_additiveJointRouter_fixed_query`, `twoModelInterpolator_tempSoftmax_optimal_iff`.

## Formalization Notes

- Appendix A proof of Proposition 3 (line 885) states that the number of
  intervals partitioning $\mathbb{R}_{\ge 0}$ is bounded by $|\mathcal{T}| - 1$ rather than
  $|\mathcal{T}|$ (conflating $\le |\mathcal{T}| - 1$ switching points with $\le |\mathcal{T}|$
  intervals): witnessed by `errata_prop3_interval_count_gt_card_sub_one` and repaired by
  `card_nonempty_optimalPolicyInterval_le`.
- Proposition 5 (lines 520–527, 927–940) asserts that an additive
  joint router $L((f_{\lambda_j}(x), f_{\lambda_{j+1}}(x)) + g(\lambda))$ with any differentiable
  embedding $g$ represents the optimal policy across general affine utilities: refuted for general
  query-dependent costs by `errata_prop5_general_cost_impossibility` and for arbitrary
  differentiable $g$ (e.g., $g = 0$) by `errata_prop5_arbitrary_g_zero_impossibility`, and
  repaired under query-separable costs (`exists_additiveJointRouter_of_separable_cost`), per fixed
  query (`exists_additiveJointRouter_fixed_query`), and via $\lambda$-modulated two-model
  interpolation (`twoModelInterpolator_tempSoftmax_optimal_iff`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_16037

open Convexity WithLp

/-! ### Interval endpoint training objective, grid deployment, and additive architecture -/

section JointRouterSetup

variable {X T : Type*}

/-- Empirical interval endpoint regret objective
$\frac{1}{2n} \sum_{\lambda \in \{\lambda_j, \lambda_{j+1}\}} \sum_{i=1}^n
\mathrm{Regret}(f(x_i, \lambda))$ for fine-tuning a joint router `f : X → ℝ → T` across an
interval $[\lambda_j, \lambda_{j+1}]$. -/
@[nolint defsWithUnderscore]
noncomputable def intervalEndpointRegret [Fintype T] [Nonempty T] {n : ℕ}
    (x : Fin n → X) (a c : X → T → ℝ) (lam_j lam_next : ℝ) (f : X → ℝ → T) : ℝ :=
  2⁻¹ * (empiricalRegret x (costAwareUtility a c lam_j) (fun q ↦ f q lam_j) +
    empiricalRegret x (costAwareUtility a c lam_next) (fun q ↦ f q lam_next))

lemma intervalEndpointRegret_def [Fintype T] [Nonempty T] {n : ℕ}
    (x : Fin n → X) (a c : X → T → ℝ) (lam_j lam_next : ℝ) (f : X → ℝ → T) :
    intervalEndpointRegret x a c lam_j lam_next f =
      2⁻¹ * (empiricalRegret x (costAwareUtility a c lam_j) (fun q ↦ f q lam_j) +
        empiricalRegret x (costAwareUtility a c lam_next) (fun q ↦ f q lam_next)) := by
  rfl

/-- Explicit double-sum expansion of `intervalEndpointRegret` with factor $(2n)^{-1}$. -/
theorem intervalEndpointRegret_eq_inv_two_mul_sum [Fintype T] [Nonempty T] {n : ℕ}
    (x : Fin n → X) (a c : X → T → ℝ) (lam_j lam_next : ℝ) (f : X → ℝ → T) :
    intervalEndpointRegret x a c lam_j lam_next f =
      (2 * (n : ℝ))⁻¹ *
        ((∑ i : Fin n,
            (optimalUtility (costAwareUtility a c lam_j) (x i) -
              costAwareUtility a c lam_j (x i) (f (x i) lam_j))) +
          ∑ i : Fin n,
            (optimalUtility (costAwareUtility a c lam_next) (x i) -
              costAwareUtility a c lam_next (x i) (f (x i) lam_next))) := by
  rw [intervalEndpointRegret_def, empiricalRegret_def, empiricalRegret_def, mul_inv]
  ring

/-- The interval endpoint regret objective is always nonnegative. -/
theorem intervalEndpointRegret_nonneg [Fintype T] [Nonempty T] {n : ℕ}
    (x : Fin n → X) (a c : X → T → ℝ) (lam_j lam_next : ℝ) (f : X → ℝ → T) :
    0 ≤ intervalEndpointRegret x a c lam_j lam_next f := by
  rw [intervalEndpointRegret_def]
  positivity [empiricalRegret_nonneg x (costAwareUtility a c lam_j) (fun q ↦ f q lam_j),
    empiricalRegret_nonneg x (costAwareUtility a c lam_next) (fun q ↦ f q lam_next)]

/-- Inference-time score router over an ordered cost grid `Λ : Fin (m + 1) → ℝ`: dispatches the
individual router `f_ind i x` when `lam = Λ i`, the bracketing interval joint router
`f_joint j x lam` when `Λ j.castSucc < lam ∧ lam < Λ j.succ`, and falls back to the nearest grid
endpoint outside `[Λ 0, Λ (Fin.last m)]`. -/
@[nolint defsWithUnderscore]
noncomputable def deployedGridScores {m : ℕ} (Λ : Fin (m + 1) → ℝ)
    (f_ind : Fin (m + 1) → X → T → ℝ) (f_joint : Fin m → X → ℝ → T → ℝ)
    (x : X) (lam : ℝ) : T → ℝ := by
  classical
  exact
    if hGrid : ∃ i : Fin (m + 1), lam = Λ i then
      f_ind hGrid.choose x
    else if hInt : ∃ j : Fin m, Λ j.castSucc < lam ∧ lam < Λ j.succ then
      f_joint hInt.choose x lam
    else if lam < Λ 0 then
      f_ind 0 x
    else
      f_ind (Fin.last m) x

/-- Under a strictly increasing cost grid `Λ`, at most one interval `(Λ j.castSucc, Λ j.succ)` can
strictly bracket a given cost sensitivity `lam`. -/
theorem bracketing_interval_unique {m : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    {lam : ℝ} {j₁ j₂ : Fin m}
    (hj₁ : Λ j₁.castSucc < lam ∧ lam < Λ j₁.succ)
    (hj₂ : Λ j₂.castSucc < lam ∧ lam < Λ j₂.succ) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact (hj₁.2.trans_le (hΛ.monotone hle)).not_gt hj₂.1
  · have hle : j₂.succ ≤ j₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact (hj₂.2.trans_le (hΛ.monotone hle)).not_gt hj₁.1

/-- On any exact grid point `lam = Λ i` of a strictly increasing grid, `deployedGridScores`
selects the corresponding individual router `f_ind i x`. -/
theorem deployedGridScores_at_grid {m : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    (f_ind : Fin (m + 1) → X → T → ℝ) (f_joint : Fin m → X → ℝ → T → ℝ)
    (x : X) (i : Fin (m + 1)) :
    deployedGridScores Λ f_ind f_joint x (Λ i) = f_ind i x := by
  classical
  have hGrid : ∃ i' : Fin (m + 1), Λ i = Λ i' := ⟨i, rfl⟩
  have hEq : hGrid.choose = i := hΛ.injective hGrid.choose_spec.symm
  simp [deployedGridScores, hGrid, hEq]

/-- Strictly inside the `j`-th grid interval `(Λ j.castSucc, Λ j.succ)` of a strictly increasing
grid, `deployedGridScores` selects the interval joint router `f_joint j x lam`. -/
theorem deployedGridScores_at_interval {m : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    (f_ind : Fin (m + 1) → X → T → ℝ) (f_joint : Fin m → X → ℝ → T → ℝ)
    (x : X) {j : Fin m} {lam : ℝ} (hlam : Λ j.castSucc < lam ∧ lam < Λ j.succ) :
    deployedGridScores Λ f_ind f_joint x lam = f_joint j x lam := by
  classical
  have hNotGrid : ¬ ∃ i : Fin (m + 1), lam = Λ i := by
    rintro ⟨i, rfl⟩
    have h₁ : j.castSucc < i := hΛ.lt_iff_lt.mp hlam.1
    have h₂ : i < j.succ := hΛ.lt_iff_lt.mp hlam.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega
  have hInt : ∃ j' : Fin m, Λ j'.castSucc < lam ∧ lam < Λ j'.succ := ⟨j, hlam⟩
  have hEq : hInt.choose = j := bracketing_interval_unique hΛ hInt.choose_spec hlam
  simp [deployedGridScores, hNotGrid, hInt, hEq]

/-- Every cost sensitivity `lam ∈ [Λ 0, Λ (Fin.last m)]` either belongs to the grid `Λ` or lies
strictly inside a unique bracketing interval `(Λ j.castSucc, Λ j.succ)`. -/
theorem mem_grid_or_exists_bracketing_interval {m : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (Λ 0) (Λ (Fin.last m))) :
    (∃ i : Fin (m + 1), lam = Λ i) ∨
      ∃! j : Fin m, Λ j.castSucc < lam ∧ lam < Λ j.succ := by
  classical
  by_cases hGrid : ∃ i : Fin (m + 1), lam = Λ i
  · exact Or.inl hGrid
  · right
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ Λ i ≤ lam
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hlam.1⟩⟩
    let i₀ : Fin (m + 1) := S.max' hS
    have hi₀_le : Λ i₀ ≤ lam := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hi₀_lt : Λ i₀ < lam := hi₀_le.lt_of_ne fun heq ↦ hGrid ⟨i₀, heq.symm⟩
    have hi₀_ne_last : i₀ ≠ Fin.last m := by
      intro hlast
      rw [hlast] at hi₀_lt
      exact hi₀_lt.not_ge hlam.2
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi₀_ne_last
    have hj_lt : lam < Λ j.succ := by
      by_contra hnot
      push Not at hnot
      have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hmax : j.succ ≤ i₀ := Finset.le_max' S j.succ hmem
      rw [← hj] at hmax
      exact Fin.castSucc_lt_succ.not_ge hmax
    have hj_br : Λ j.castSucc < lam ∧ lam < Λ j.succ := ⟨hj.symm ▸ hi₀_lt, hj_lt⟩
    exact ⟨j, hj_br, fun j' hj' ↦ bracketing_interval_unique hΛ hj' hj_br⟩

/-- Additive two-model joint router architecture
$f(x, \lambda) = L((f_{\lambda_j}(x), f_{\lambda_{j+1}}(x)) + g(\lambda))$, applying an affine
layer `L` to the sum of concatenated endpoint predictions `(f_j x, f_next x)` and a cost
embedding `g lam`. -/
@[nolint defsWithUnderscore]
def additiveJointRouter (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ))
    (f_j f_next : X → T → ℝ) (g : ℝ → (T → ℝ) × (T → ℝ)) (x : X) (lam : ℝ) : T → ℝ :=
  L ((f_j x, f_next x) + g lam)

lemma additiveJointRouter_def (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ))
    (f_j f_next : X → T → ℝ) (g : ℝ → (T → ℝ) × (T → ℝ)) :
    additiveJointRouter L f_j f_next g = fun x lam ↦ L ((f_j x, f_next x) + g lam) := by
  rfl

@[simp, grind =]
lemma additiveJointRouter_apply (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ))
    (f_j f_next : X → T → ℝ) (g : ℝ → (T → ℝ) × (T → ℝ)) (x : X) (lam : ℝ) (t : T) :
    additiveJointRouter L f_j f_next g x lam t = L ((f_j x, f_next x) + g lam) t := by
  rfl

/-- Additive separability of `additiveJointRouter`: every affine map applied to
`(f_j x, f_next x) + g lam` decomposes into a pure query score vector `L.linear (f_j x, f_next x)`
plus a pure cost-sensitivity score vector `L (g lam)`. -/
theorem additiveJointRouter_eq_add (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ))
    (f_j f_next : X → T → ℝ) (g : ℝ → (T → ℝ) × (T → ℝ)) (x : X) (lam : ℝ) :
    additiveJointRouter L f_j f_next g x lam = L.linear (f_j x, f_next x) + L (g lam) := by
  have hv := L.map_vadd (g lam) (f_j x, f_next x)
  simpa [additiveJointRouter_def, vadd_eq_add] using hv

/-- Shifting every treatment score by a treatment-independent constant `c` leaves the
temperature-scaled softmax distribution `tempSoftmax τ` invariant. -/
theorem tempSoftmax_add_const [Fintype T] [Nonempty T] (τ : ℝ) (z : T → ℝ) (c : ℝ) :
    tempSoftmax τ (fun t ↦ z t + c) = tempSoftmax τ z := by
  ext t
  simp only [tempSoftmax_weights_apply, add_div]
  exact congrFun (Finset.softmax_add_const Finset.univ (fun s ↦ z s / τ) (c / τ)) t

end JointRouterSetup

/-! ### Piecewise-constant optimal policy across cost sensitivities -/

section PiecewiseConstantPolicy

variable {X T : Type*}

/-- Set of nonnegative cost sensitivities $\lambda \ge 0$ at which treatment `t` is optimal for
`costAwareUtility a c lam` on query `x`. -/
@[nolint defsWithUnderscore]
def optimalLambdaSet (a c : X → T → ℝ) (x : X) (t : T) : Set ℝ :=
  {lam : ℝ | 0 ≤ lam ∧ IsOptimalTreatment (costAwareUtility a c lam) x t}

lemma optimalLambdaSet_def (a c : X → T → ℝ) (x : X) (t : T) :
    optimalLambdaSet a c x t =
      {lam : ℝ | 0 ≤ lam ∧ IsOptimalTreatment (costAwareUtility a c lam) x t} := by
  rfl

@[simp, grind =]
lemma mem_optimalLambdaSet {a c : X → T → ℝ} {x : X} {t : T} {lam : ℝ} :
    lam ∈ optimalLambdaSet a c x t ↔
      0 ≤ lam ∧ IsOptimalTreatment (costAwareUtility a c lam) x t := by
  rfl

/-- Two affine treatment utility lines with distinct execution costs intersect at most once. -/
theorem subsingleton_costAwareUtility_eq_of_cost_ne {a c : X → T → ℝ} {x : X} {t₁ t₂ : T}
    (hne : c x t₁ ≠ c x t₂) :
    {lam : ℝ | costAwareUtility a c lam x t₁ = costAwareUtility a c lam x t₂}.Subsingleton := by
  intro lam₁ h₁ lam₂ h₂
  simp only [Set.mem_ofPred_eq, costAwareUtility_apply] at h₁ h₂
  have hmul : (lam₁ - lam₂) * (c x t₁ - c x t₂) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hlam | hc
  · exact sub_eq_zero.mp hlam
  · exact False.elim (hne (sub_eq_zero.mp hc))

/-- Convexity of the optimality region `optimalLambdaSet a c x t` in $\mathbb{R}$. -/
theorem convex_optimalLambdaSet (a c : X → T → ℝ) (x : X) (t : T) :
    Convex ℝ (optimalLambdaSet a c x t) := by
  intro lam₁ h₁ lam₂ h₂ u v hu hv huv
  rw [mem_optimalLambdaSet] at h₁ h₂ ⊢
  refine ⟨by positivity [h₁.1, h₂.1], ?_⟩
  rw [isOptimalTreatment_iff] at h₁ h₂ ⊢
  intro s
  have hv_eq : v = 1 - u := by linarith
  have hcomb : ∀ r : T,
      costAwareUtility a c (u • lam₁ + v • lam₂) x r =
        u * costAwareUtility a c lam₁ x r + v * costAwareUtility a c lam₂ x r := by
    intro r
    simp only [costAwareUtility_apply, smul_eq_mul, hv_eq]
    ring
  rw [hcomb s, hcomb t]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2 s) hu)
    (mul_le_mul_of_nonneg_left (h₂.2 s) hv)

/-- Every treatment's optimality region `optimalLambdaSet a c x t` is order-connected (an interval
in $[0, \infty)$). -/
theorem ordConnected_optimalLambdaSet (a c : X → T → ℝ) (x : X) (t : T) :
    (optimalLambdaSet a c x t).OrdConnected :=
  (convex_optimalLambdaSet a c x t).ordConnected

/-- Tie-broken optimal policy fiber
$\{\lambda \ge 0 \mid \min \arg\max_{s \in \mathcal{T}} \hat{Y}_x^\lambda(s) = t\}$ on which
`optimalTreatment` selects `t`. -/
@[nolint defsWithUnderscore]
def optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) (t : T) : Set ℝ :=
  {lam : ℝ | 0 ≤ lam ∧ optimalTreatment (costAwareUtility a c lam) x = t}

lemma optimalPolicyInterval_def [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) (t : T) :
    optimalPolicyInterval a c x t =
      {lam : ℝ | 0 ≤ lam ∧ optimalTreatment (costAwareUtility a c lam) x = t} := by
  rfl

@[simp, grind =]
lemma mem_optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    {a c : X → T → ℝ} {x : X} {t : T} {lam : ℝ} :
    lam ∈ optimalPolicyInterval a c x t ↔
      0 ≤ lam ∧ optimalTreatment (costAwareUtility a c lam) x = t := by
  rfl

/-- Every point of `optimalPolicyInterval a c x t` belongs to `optimalLambdaSet a c x t`. -/
theorem optimalPolicyInterval_subset_optimalLambdaSet [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) (t : T) :
    optimalPolicyInterval a c x t ⊆ optimalLambdaSet a c x t := by
  rintro lam ⟨hlam, rfl⟩
  exact ⟨hlam, isOptimalTreatment_optimalTreatment (costAwareUtility a c lam) x⟩

/-- Order-theoretic characterization of the canonical tie-broken `optimalTreatment`: `t` is
selected if and only if it strictly beats all strictly smaller treatments `s < t` and weakly beats
all treatments `s ≥ t`. -/
theorem optimalTreatment_eq_iff [Fintype T] [Nonempty T] [LinearOrder T]
    {Y : X → T → ℝ} {x : X} {t : T} :
    optimalTreatment Y x = t ↔
      (∀ s < t, Y x s < Y x t) ∧ (∀ s, t ≤ s → Y x s ≤ Y x t) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlt, hle⟩ ↦ ?_⟩
  · have hopt : IsOptimalTreatment Y x t :=
      h ▸ isOptimalTreatment_optimalTreatment Y x
    refine ⟨fun s hst ↦ ?_, fun s _ ↦ isOptimalTreatment_iff.mp hopt s⟩
    have hs_le : Y x s ≤ Y x t := isOptimalTreatment_iff.mp hopt s
    refine hs_le.lt_of_ne fun heq ↦ ?_
    have hs_opt : IsOptimalTreatment Y x s :=
      isOptimalTreatment_iff.mpr fun r ↦ (isOptimalTreatment_iff.mp hopt r).trans heq.symm.le
    have hmin : t ≤ s := h ▸ optimalTreatment_le_of_isOptimalTreatment hs_opt
    exact hst.not_ge hmin
  · have ht_opt : IsOptimalTreatment Y x t := by
      rw [isOptimalTreatment_iff]
      intro s
      rcases lt_or_ge s t with hst | hts
      · exact (hlt s hst).le
      · exact hle s hts
    have h₁ : optimalTreatment Y x ≤ t := optimalTreatment_le_of_isOptimalTreatment ht_opt
    have h₂ : t ≤ optimalTreatment Y x := by
      by_contra hnot
      push Not at hnot
      have hstrict : Y x (optimalTreatment Y x) < Y x t := hlt _ hnot
      have hge : Y x t ≤ Y x (optimalTreatment Y x) :=
        isOptimalTreatment_iff.mp (isOptimalTreatment_optimalTreatment Y x) t
      exact hstrict.not_ge hge
    exact le_antisymm h₁ h₂

/-- When each treatment coordinate `fun x ↦ Y x t` is measurable, the canonical tie-broken policy
`optimalTreatment Y : X → T` is measurable. -/
theorem measurable_optimalTreatment [Fintype T] [Nonempty T] [LinearOrder T]
    [MeasurableSpace X] [MeasurableSpace T]
    {Y : X → T → ℝ} (hY : ∀ t : T, Measurable (fun x ↦ Y x t)) :
    Measurable (optimalTreatment Y) := by
  intro S _
  have hS : optimalTreatment Y ⁻¹' S =
      ⋃ t ∈ S.toFinite.toFinset, {x : X | optimalTreatment Y x = t} := by
    ext x
    simp
  rw [hS]
  refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
  have hfib : {x : X | optimalTreatment Y x = t} =
      (⋂ s ∈ Finset.univ.filter (· < t), {x : X | Y x s < Y x t}) ∩
        ⋂ s ∈ Finset.univ.filter (t ≤ ·), {x : X | Y x s ≤ Y x t} := by
    ext x
    simp [optimalTreatment_eq_iff]
  rw [hfib]
  exact (Finset.measurableSet_biInter _ fun s _ ↦ measurableSet_lt (hY s) (hY t)).inter
    (Finset.measurableSet_biInter _ fun s _ ↦ measurableSet_le (hY s) (hY t))

/-- For positive temperature `0 < τ`, applying `tempSoftmax τ` preserves the tie-broken
`optimalTreatment` selector identically. -/
theorem optimalTreatment_tempSoftmax_eq [Fintype T] [Nonempty T] [LinearOrder T]
    {τ : ℝ} (hτ : 0 < τ) (f : X → T → ℝ) (x : X) :
    optimalTreatment (fun q t ↦ (tempSoftmax τ (f q)).weights t) x = optimalTreatment f x := by
  rw [optimalTreatment_eq_iff]
  have h := (optimalTreatment_eq_iff (Y := f) (x := x) (t := optimalTreatment f x)).mp rfl
  exact ⟨fun s hs ↦ (tempSoftmax_lt_iff hτ (f x) s _).mpr (h.1 s hs),
    fun s hs ↦ (tempSoftmax_le_iff hτ (f x) s _).mpr (h.2 s hs)⟩

/-- Each fiber `optimalPolicyInterval a c x t` of the tie-broken optimal policy is convex in
$\mathbb{R}$. -/
theorem convex_optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) (t : T) :
    Convex ℝ (optimalPolicyInterval a c x t) := by
  intro lam₁ h₁ lam₂ h₂ u v hu hv huv
  rw [mem_optimalPolicyInterval] at h₁ h₂ ⊢
  refine ⟨by positivity [h₁.1, h₂.1], ?_⟩
  rw [optimalTreatment_eq_iff] at h₁ h₂ ⊢
  have hv_eq : v = 1 - u := by linarith
  have hcomb : ∀ r : T,
      costAwareUtility a c (u • lam₁ + v • lam₂) x r =
        u * costAwareUtility a c lam₁ x r + v * costAwareUtility a c lam₂ x r := by
    intro r
    simp only [costAwareUtility_apply, smul_eq_mul, hv_eq]
    ring
  refine ⟨fun s hst ↦ ?_, fun s hts ↦ ?_⟩
  · rw [hcomb s, hcomb t]
    rcases hu.eq_or_lt with rfl | hu_pos
    · subst hv_eq
      simpa using h₂.2.1 s hst
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₁.2.1 s hst) hu_pos)
        (mul_le_mul_of_nonneg_left (h₂.2.1 s hst).le hv)
  · rw [hcomb s, hcomb t]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 s hts) hu)
      (mul_le_mul_of_nonneg_left (h₂.2.2 s hts) hv)

/-- Each fiber `optimalPolicyInterval a c x t` is order-connected (an interval in $[0, \infty)$ on
which `optimalTreatment` remains constant and equal to `t`). -/
theorem ordConnected_optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) (t : T) :
    (optimalPolicyInterval a c x t).OrdConnected :=
  (convex_optimalPolicyInterval a c x t).ordConnected

/-- The intervals `optimalPolicyInterval a c x t` cover the entire nonnegative cost half-line
$[0, \infty)$. -/
theorem iUnion_optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) :
    (⋃ t : T, optimalPolicyInterval a c x t) = Set.Ici (0 : ℝ) := by
  ext lam
  simp [mem_optimalPolicyInterval]

/-- Distinct treatments have pairwise disjoint optimal policy intervals. -/
theorem pairwiseDisjoint_optimalPolicyInterval [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) :
    Pairwise fun t₁ t₂ ↦ Disjoint (optimalPolicyInterval a c x t₁)
      (optimalPolicyInterval a c x t₂) := by
  intro t₁ t₂ hne
  rw [Set.disjoint_left]
  rintro lam ⟨_, h₁⟩ ⟨_, h₂⟩
  exact hne (h₁.symm.trans h₂)

/-- The number of nonempty optimal-treatment intervals partitioning $[0, \infty)$ is at most
`Fintype.card T`. -/
theorem card_nonempty_optimalPolicyInterval_le [Fintype T] [Nonempty T] [LinearOrder T]
    (a c : X → T → ℝ) (x : X) :
    {t : T | (optimalPolicyInterval a c x t).Nonempty}.toFinite.toFinset.card ≤
      Fintype.card T :=
  Finset.card_le_univ _

/-- Counterexample to bounding the number of optimal-policy intervals on $\mathbb{R}_{\ge 0}$ by
$|\mathcal{T}| - 1$: on `X = EuclideanSpace ℝ (Fin 1)` and `T = Fin 2` with smooth nonnegative
query-dependent accuracy `![2 + (ofLp x 0) ^ 2, 1 + (ofLp x 0) ^ 2]` and cost `![2, 0]`, at every
query `x : EuclideanSpace ℝ (Fin 1)` treatment `0` is uniquely optimal at `lam = 0` and treatment
`1` is uniquely optimal at `lam = 1`, yielding `2 > Fintype.card (Fin 2) - 1 = 1` nonempty
optimal-policy intervals for `optimalPolicyInterval` and for any optimal treatment selector on
$\mathbb{R}_{\ge 0}$. -/
theorem errata_prop3_interval_count_gt_card_sub_one :
    ∃ a c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ,
      (∀ x t, 0 ≤ a x t ∧ 0 ≤ c x t) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        (0 : ℝ) ∈ optimalPolicyInterval a c x 0 ∧
        (1 : ℝ) ∈ optimalPolicyInterval a c x 1 ∧
        Fintype.card (Fin 2) - 1 <
          {t : Fin 2 | (optimalPolicyInterval a c x t).Nonempty}.toFinite.toFinset.card ∧
        ∀ sel : ℝ → Fin 2,
          (∀ lam ≥ 0, IsOptimalTreatment (costAwareUtility a c lam) x (sel lam)) →
            sel 0 = 0 ∧ sel 1 = 1 ∧
              Fintype.card (Fin 2) - 1 <
                {t : Fin 2 | ∃ lam ≥ 0, sel lam = t}.toFinite.toFinset.card := by
  let a : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun x ↦ ![2 + (ofLp x 0) ^ 2, 1 + (ofLp x 0) ^ 2]
  let c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun _ ↦ ![2, 0]
  refine ⟨a, c, ?_, fun x ↦ ?_⟩
  · intro x t
    fin_cases t <;> simp only [a, c, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      exact ⟨by positivity [sq_nonneg (ofLp x 0)], by norm_num⟩
  · have hu₀ : IsUniqueOptimalTreatment (costAwareUtility a c 0) x 0 := by
      rw [isUniqueOptimalTreatment_iff]
      intro t ht
      fin_cases t <;> (try contradiction)
      simp only [a, c, costAwareUtility_apply, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have hu₁ : IsUniqueOptimalTreatment (costAwareUtility a c 1) x 1 := by
      rw [isUniqueOptimalTreatment_iff]
      intro t ht
      fin_cases t <;> (try contradiction)
      simp only [a, c, costAwareUtility_apply, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    have hm₀ : (0 : ℝ) ∈ optimalPolicyInterval a c x 0 :=
      mem_optimalPolicyInterval.mpr ⟨le_rfl,
        hu₀.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)⟩
    have hm₁ : (1 : ℝ) ∈ optimalPolicyInterval a c x 1 :=
      mem_optimalPolicyInterval.mpr ⟨zero_le_one,
        hu₁.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)⟩
    refine ⟨hm₀, hm₁, ?_, ?_⟩
    · have hfilt : {t : Fin 2 | (optimalPolicyInterval a c x t).Nonempty}.toFinite.toFinset =
          Finset.univ := by
        ext t
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, iff_true]
        fin_cases t
        · exact ⟨0, hm₀⟩
        · exact ⟨1, hm₁⟩
      rw [hfilt]
      norm_num
    · intro sel hsel
      have hs₀ : sel 0 = 0 := hu₀.eq_of_isOptimalTreatment (hsel 0 le_rfl)
      have hs₁ : sel 1 = 1 := hu₁.eq_of_isOptimalTreatment (hsel 1 zero_le_one)
      refine ⟨hs₀, hs₁, ?_⟩
      have hfilt : {t : Fin 2 | ∃ lam ≥ 0, sel lam = t}.toFinite.toFinset = Finset.univ := by
        ext t
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, iff_true]
        fin_cases t
        · exact ⟨0, le_rfl, hs₀⟩
        · exact ⟨1, zero_le_one, hs₁⟩
      rw [hfilt]
      norm_num

end PiecewiseConstantPolicy

/-! ### Affine closure of cost-aware utility and two-model interval interpolation -/

section AffineClosureAndInterpolation

variable {X T : Type*}

/-- Convex interpolation weight
$\alpha(\lambda) := \frac{\lambda_{j+1} - \lambda}{\lambda_{j+1} - \lambda_j}$ locating `lam`
inside an interval $[\lambda_j, \lambda_{j+1}]$. -/
@[nolint defsWithUnderscore]
noncomputable def intervalWeight (lam_j lam_next lam : ℝ) : ℝ :=
  (lam_next - lam) / (lam_next - lam_j)

lemma intervalWeight_def (lam_j lam_next : ℝ) :
    intervalWeight lam_j lam_next = fun lam ↦ (lam_next - lam) / (lam_next - lam_j) := by
  rfl

@[simp, grind =]
lemma intervalWeight_apply (lam_j lam_next lam : ℝ) :
    intervalWeight lam_j lam_next lam = (lam_next - lam) / (lam_next - lam_j) := by
  rfl

/-- At the left endpoint `lam_j < lam_next`, `intervalWeight` evaluates to `1`. -/
theorem intervalWeight_left {lam_j lam_next : ℝ} (h_lt : lam_j < lam_next) :
    intervalWeight lam_j lam_next lam_j = 1 :=
  div_self (sub_pos.mpr h_lt).ne'

/-- At the right endpoint `lam_next`, `intervalWeight` evaluates to `0`. -/
theorem intervalWeight_right (lam_j lam_next : ℝ) :
    intervalWeight lam_j lam_next lam_next = 0 := by
  simp [intervalWeight_apply]

/-- For `lam ∈ [lam_j, lam_next]` with `lam_j < lam_next`, `intervalWeight` is nonnegative. -/
theorem intervalWeight_nonneg {lam_j lam_next lam : ℝ} (h_lt : lam_j < lam_next)
    (h_mem : lam ∈ Set.Icc lam_j lam_next) :
    0 ≤ intervalWeight lam_j lam_next lam :=
  div_nonneg (sub_nonneg.mpr h_mem.2) (sub_pos.mpr h_lt).le

/-- For `lam ∈ [lam_j, lam_next]` with `lam_j < lam_next`, `intervalWeight` is at most `1`. -/
theorem intervalWeight_le_one {lam_j lam_next lam : ℝ} (h_lt : lam_j < lam_next)
    (h_mem : lam ∈ Set.Icc lam_j lam_next) :
    intervalWeight lam_j lam_next lam ≤ 1 :=
  (div_le_one (sub_pos.mpr h_lt)).mpr (sub_le_sub_left h_mem.1 lam_next)

/-- For `lam ∈ [lam_j, lam_next]` with `lam_j < lam_next`, `1 - intervalWeight` is nonnegative. -/
theorem one_sub_intervalWeight_nonneg {lam_j lam_next lam : ℝ} (h_lt : lam_j < lam_next)
    (h_mem : lam ∈ Set.Icc lam_j lam_next) :
    0 ≤ 1 - intervalWeight lam_j lam_next lam :=
  sub_nonneg.mpr (intervalWeight_le_one h_lt h_mem)

/-- Endpoint convex-combination identity $\alpha \lambda_j + (1 - \alpha) \lambda_{j+1} = \lambda$
for `intervalWeight`. -/
theorem intervalWeight_mul_add_one_sub_mul {lam_j lam_next : ℝ} (h_lt : lam_j < lam_next)
    (lam : ℝ) :
    intervalWeight lam_j lam_next lam * lam_j +
      (1 - intervalWeight lam_j lam_next lam) * lam_next = lam := by
  have hne : lam_next - lam_j ≠ 0 := (sub_pos.mpr h_lt).ne'
  rw [intervalWeight_apply]
  field_simp
  ring

/-- Affine closure of `costAwareUtility`: for any distinct endpoints `lam_j < lam_next`,
$\hat{Y}_x^\lambda(t) = \alpha \hat{Y}_x^{\lambda_j}(t) +
(1 - \alpha) \hat{Y}_x^{\lambda_{j+1}}(t)$ with
$\alpha = \mathrm{intervalWeight}(\lambda_j, \lambda_{j+1}, \lambda)$. -/
theorem costAwareUtility_eq_intervalWeight_comb {lam_j lam_next : ℝ} (h_lt : lam_j < lam_next)
    (a c : X → T → ℝ) (lam : ℝ) (x : X) (t : T) :
    costAwareUtility a c lam x t =
      intervalWeight lam_j lam_next lam * costAwareUtility a c lam_j x t +
        (1 - intervalWeight lam_j lam_next lam) * costAwareUtility a c lam_next x t := by
  calc
    costAwareUtility a c lam x t
      = a x t - (intervalWeight lam_j lam_next lam * lam_j +
          (1 - intervalWeight lam_j lam_next lam) * lam_next) * c x t := by
        rw [intervalWeight_mul_add_one_sub_mul h_lt, costAwareUtility_apply]
    _ = intervalWeight lam_j lam_next lam * costAwareUtility a c lam_j x t +
          (1 - intervalWeight lam_j lam_next lam) * costAwareUtility a c lam_next x t := by
        simp only [costAwareUtility_apply]
        ring

/-- Full convex-combination closure on `[lam_j, lam_next]`: for `lam_j < lam_next` and
`lam ∈ Set.Icc lam_j lam_next`, the weights `α` and `1 - α` are nonnegative, sum to `1`, and
reconstruct `costAwareUtility a c lam` from the two interval endpoints. -/
theorem costAwareUtility_convex_comb_endpoints {lam_j lam_next lam : ℝ} (h_lt : lam_j < lam_next)
    (h_mem : lam ∈ Set.Icc lam_j lam_next) (a c : X → T → ℝ) (x : X) :
    0 ≤ intervalWeight lam_j lam_next lam ∧
      0 ≤ 1 - intervalWeight lam_j lam_next lam ∧
      ∀ t : T, costAwareUtility a c lam x t =
        intervalWeight lam_j lam_next lam * costAwareUtility a c lam_j x t +
          (1 - intervalWeight lam_j lam_next lam) * costAwareUtility a c lam_next x t :=
  ⟨intervalWeight_nonneg h_lt h_mem,
    one_sub_intervalWeight_nonneg h_lt h_mem,
    costAwareUtility_eq_intervalWeight_comb h_lt a c lam x⟩

/-- Two-model interval interpolator
$\alpha(\lambda) f_{\lambda_j}(x)_t + (1 - \alpha(\lambda)) f_{\lambda_{j+1}}(x)_t$ combining two
endpoint predictors `f_j` and `f_next`. -/
@[nolint defsWithUnderscore]
noncomputable def twoModelInterpolator (lam_j lam_next : ℝ) (f_j f_next : X → T → ℝ)
    (x : X) (lam : ℝ) (t : T) : ℝ :=
  intervalWeight lam_j lam_next lam * f_j x t +
    (1 - intervalWeight lam_j lam_next lam) * f_next x t

lemma twoModelInterpolator_def (lam_j lam_next : ℝ) (f_j f_next : X → T → ℝ) :
    twoModelInterpolator lam_j lam_next f_j f_next =
      fun x lam t ↦ intervalWeight lam_j lam_next lam * f_j x t +
        (1 - intervalWeight lam_j lam_next lam) * f_next x t := by
  rfl

@[simp, grind =]
lemma twoModelInterpolator_apply (lam_j lam_next : ℝ) (f_j f_next : X → T → ℝ)
    (x : X) (lam : ℝ) (t : T) :
    twoModelInterpolator lam_j lam_next f_j f_next x lam t =
      intervalWeight lam_j lam_next lam * f_j x t +
        (1 - intervalWeight lam_j lam_next lam) * f_next x t := by
  rfl

/-- Sufficiency of two endpoint models per interval: if `f_j` and `f_next` match the endpoint
utilities at `lam_j < lam_next`, `twoModelInterpolator` reconstructs `costAwareUtility a c lam`
identically. -/
theorem twoModelInterpolator_eq_costAwareUtility {lam_j lam_next : ℝ} (h_lt : lam_j < lam_next)
    {a c f_j f_next : X → T → ℝ} (hf_j : f_j = costAwareUtility a c lam_j)
    (hf_next : f_next = costAwareUtility a c lam_next) (x : X) (lam : ℝ) (t : T) :
    twoModelInterpolator lam_j lam_next f_j f_next x lam t = costAwareUtility a c lam x t := by
  rw [twoModelInterpolator_apply, hf_j, hf_next,
    ← costAwareUtility_eq_intervalWeight_comb h_lt a c lam x t]

/-- Uniform interpolation error stability over `[lam_j, lam_next]`: `ε`-accurate endpoint models
yield an `ε`-accurate interpolated utility everywhere on `Set.Icc lam_j lam_next`. -/
theorem abs_twoModelInterpolator_sub_costAwareUtility_le {lam_j lam_next lam ε : ℝ}
    (h_lt : lam_j < lam_next) (h_mem : lam ∈ Set.Icc lam_j lam_next)
    {a c f_j f_next : X → T → ℝ} {x : X} {t : T}
    (herr_j : |f_j x t - costAwareUtility a c lam_j x t| ≤ ε)
    (herr_next : |f_next x t - costAwareUtility a c lam_next x t| ≤ ε) :
    |twoModelInterpolator lam_j lam_next f_j f_next x lam t - costAwareUtility a c lam x t| ≤
      ε := by
  have hα₀ : 0 ≤ intervalWeight lam_j lam_next lam := intervalWeight_nonneg h_lt h_mem
  have hα₁ : 0 ≤ 1 - intervalWeight lam_j lam_next lam := one_sub_intervalWeight_nonneg h_lt h_mem
  have hdiff : twoModelInterpolator lam_j lam_next f_j f_next x lam t -
      costAwareUtility a c lam x t =
      intervalWeight lam_j lam_next lam * (f_j x t - costAwareUtility a c lam_j x t) +
        (1 - intervalWeight lam_j lam_next lam) *
          (f_next x t - costAwareUtility a c lam_next x t) := by
    rw [twoModelInterpolator_apply, costAwareUtility_eq_intervalWeight_comb h_lt a c lam x t]
    ring
  rw [hdiff]
  calc
    |intervalWeight lam_j lam_next lam * (f_j x t - costAwareUtility a c lam_j x t) +
        (1 - intervalWeight lam_j lam_next lam) *
          (f_next x t - costAwareUtility a c lam_next x t)|
      ≤ |intervalWeight lam_j lam_next lam * (f_j x t - costAwareUtility a c lam_j x t)| +
          |(1 - intervalWeight lam_j lam_next lam) *
            (f_next x t - costAwareUtility a c lam_next x t)| := abs_add_le _ _
    _ = intervalWeight lam_j lam_next lam * |f_j x t - costAwareUtility a c lam_j x t| +
          (1 - intervalWeight lam_j lam_next lam) *
            |f_next x t - costAwareUtility a c lam_next x t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg hα₁]
    _ ≤ intervalWeight lam_j lam_next lam * ε + (1 - intervalWeight lam_j lam_next lam) * ε :=
      add_le_add (mul_le_mul_of_nonneg_left herr_j hα₀)
        (mul_le_mul_of_nonneg_left herr_next hα₁)
    _ = ε := by ring

end AffineClosureAndInterpolation

/-! ### Expressivity of additive two-model joint routers: counterexamples and sharp repairs -/

section ArchitectureExpressivity

variable {X T : Type*}

/-- Impossibility of representing the optimal policy across general query-dependent costs with an
additive joint architecture: on `X = EuclideanSpace ℝ (Fin 1)`, `T = Fin 2`, and interval
`[0, 2]`, there exist smooth nonnegative accuracy and cost functions and distinct queries
`x₀ ≠ x₁` with unique optimal treatments at `(x₀, 1/4)`, `(x₀, 1)`, `(x₁, 1/4)`, and `(x₁, 1)`
such that no affine map `L`, endpoint predictors `f_j, f_next`, cost embedding `g`, and
temperature `τ > 0` can match `optimalTreatment` (or `IsOptimalTreatment`) over
`EuclideanSpace ℝ (Fin 1) × [0, 2]`. -/
theorem errata_prop5_general_cost_impossibility :
    ∃ (a c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 1)),
      x₀ ≠ x₁ ∧
      (∀ x t, 0 ≤ a x t ∧ 0 ≤ c x t) ∧
      IsUniqueOptimalTreatment (costAwareUtility a c (1 / 4)) x₀ 0 ∧
      IsUniqueOptimalTreatment (costAwareUtility a c 1) x₀ 1 ∧
      IsUniqueOptimalTreatment (costAwareUtility a c (1 / 4)) x₁ 1 ∧
      IsUniqueOptimalTreatment (costAwareUtility a c 1) x₁ 0 ∧
      (∀ ⦃τ : ℝ⦄, 0 < τ →
        ∀ (L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] (Fin 2 → ℝ))
          (f_j f_next : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
          (g : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
          ¬ (∀ x : EuclideanSpace ℝ (Fin 1), ∀ lam ∈ Set.Icc (0 : ℝ) 2,
            optimalTreatment
              (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t)
              x = optimalTreatment (costAwareUtility a c lam) x)) ∧
      (∀ ⦃τ : ℝ⦄, 0 < τ →
        ∀ (L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] (Fin 2 → ℝ))
          (f_j f_next : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
          (g : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
          ¬ (∀ x : EuclideanSpace ℝ (Fin 1), ∀ lam ∈ Set.Icc (0 : ℝ) 2, ∀ t : Fin 2,
            IsOptimalTreatment
              (fun q t' ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t')
              x t ↔ IsOptimalTreatment (costAwareUtility a c lam) x t)) := by
  let a : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun q ↦ ![(ofLp q 0 - 1) ^ 2 + 1, (ofLp q 0) ^ 2 + 1]
  let c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun q ↦ ![2 * (ofLp q 0 - 1) ^ 2, 2 * (ofLp q 0) ^ 2]
  let x₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hx_ne : x₀ ≠ x₁ := by
    intro h
    have h0 : ofLp x₀ 0 = ofLp x₁ 0 :=
      congrFun (congrArg (ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) h) 0
    norm_num [x₀, x₁] at h0
  have hu_f14 : IsUniqueOptimalTreatment (costAwareUtility a c (1 / 4)) x₀ 0 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction); norm_num [a, c, x₀, costAwareUtility_apply]
  have hu_f1 : IsUniqueOptimalTreatment (costAwareUtility a c 1) x₀ 1 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction); norm_num [a, c, x₀, costAwareUtility_apply]
  have hu_t14 : IsUniqueOptimalTreatment (costAwareUtility a c (1 / 4)) x₁ 1 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction); norm_num [a, c, x₁, costAwareUtility_apply]
  have hu_t1 : IsUniqueOptimalTreatment (costAwareUtility a c 1) x₁ 0 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction); norm_num [a, c, x₁, costAwareUtility_apply]
  have hno_opt : ∀ ⦃τ : ℝ⦄, 0 < τ →
      ∀ (L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] (Fin 2 → ℝ))
        (f_j f_next : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
        (g : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
        ¬ (∀ x : EuclideanSpace ℝ (Fin 1), ∀ lam ∈ Set.Icc (0 : ℝ) 2,
          optimalTreatment
            (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t)
            x = optimalTreatment (costAwareUtility a c lam) x) := by
    intro τ hτ L f_j f_next g hall
    have hmem14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
    have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
    have hop_f14 : optimalTreatment (costAwareUtility a c (1 / 4)) x₀ = 0 :=
      hu_f14.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
    have hop_f1 : optimalTreatment (costAwareUtility a c 1) x₀ = 1 :=
      hu_f1.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
    have hop_t14 : optimalTreatment (costAwareUtility a c (1 / 4)) x₁ = 1 :=
      hu_t14.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
    have hop_t1 : optimalTreatment (costAwareUtility a c 1) x₁ = 0 :=
      hu_t1.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)
    have hs_f14 := hall x₀ (1 / 4) hmem14
    have hs_f1 := hall x₀ 1 hmem1
    have hs_t14 := hall x₁ (1 / 4) hmem14
    have hs_t1 := hall x₁ 1 hmem1
    rw [optimalTreatment_tempSoftmax_eq hτ, hop_f14, optimalTreatment_eq_iff] at hs_f14
    rw [optimalTreatment_tempSoftmax_eq hτ, hop_f1, optimalTreatment_eq_iff] at hs_f1
    rw [optimalTreatment_tempSoftmax_eq hτ, hop_t14, optimalTreatment_eq_iff] at hs_t14
    rw [optimalTreatment_tempSoftmax_eq hτ, hop_t1, optimalTreatment_eq_iff] at hs_t1
    have ineq₁ := hs_f14.2 1 (by decide)
    have ineq₂ := hs_f1.1 0 (by decide)
    have ineq₃ := hs_t14.1 0 (by decide)
    have ineq₄ := hs_t1.2 1 (by decide)
    have hsep : ∀ x lam t,
        additiveJointRouter L f_j f_next g x lam t =
          L.linear (f_j x, f_next x) t + L (g lam) t :=
      fun x lam t ↦ congrFun (additiveJointRouter_eq_add L f_j f_next g x lam) t
    simp only [hsep] at ineq₁ ineq₂ ineq₃ ineq₄
    linarith
  refine ⟨a, c, x₀, x₁, hx_ne, ?_, hu_f14, hu_f1, hu_t14, hu_t1, hno_opt, ?_⟩
  · intro q t
    fin_cases t <;> simp only [a, c, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      exact ⟨by positivity [sq_nonneg (ofLp q 0 - 1), sq_nonneg (ofLp q 0)],
        by positivity [sq_nonneg (ofLp q 0 - 1), sq_nonneg (ofLp q 0)]⟩
  · intro τ hτ L f_j f_next g hall
    refine hno_opt hτ L f_j f_next g fun x lam hlam ↦ le_antisymm ?_ ?_
    · exact optimalTreatment_le_of_isOptimalTreatment
        ((hall x lam hlam _).mpr (isOptimalTreatment_optimalTreatment _ _))
    · exact optimalTreatment_le_of_isOptimalTreatment
        ((hall x lam hlam _).mp (isOptimalTreatment_optimalTreatment _ _))

/-- Impossibility under an arbitrary differentiable embedding `g`: taking the constant zero map
`g = 0` (which is differentiable), `additiveJointRouter` becomes independent of `lam` and cannot
track optimal treatments across `[0, 2]` even at a single query `x₀ : EuclideanSpace ℝ (Fin 1)`. -/
theorem errata_prop5_arbitrary_g_zero_impossibility :
    Differentiable ℝ (fun _ : ℝ ↦ (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ))) ∧
    ∃ (a c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ x t, 0 ≤ a x t ∧ 0 ≤ c x t) ∧
      ∀ ⦃τ : ℝ⦄, 0 < τ →
        ∀ (L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] (Fin 2 → ℝ))
          (f_j f_next : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ),
          ¬ (∀ lam ∈ Set.Icc (0 : ℝ) 2,
            optimalTreatment
              (fun q t ↦
                (tempSoftmax τ (additiveJointRouter L f_j f_next (fun _ ↦ 0) q lam)).weights t)
              x₀ = optimalTreatment (costAwareUtility a c lam) x₀) := by
  let a : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
    fun q ↦ ![2 + (ofLp q 0) ^ 2, 1 + (ofLp q 0) ^ 2]
  let c : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun _ ↦ ![2, 0]
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨differentiable_const 0, a, c, x₀, ?_, ?_⟩
  · intro q t
    fin_cases t <;> simp only [a, c, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      exact ⟨by positivity [sq_nonneg (ofLp q 0)], by norm_num⟩
  · intro τ _ L f_j f_next hall
    have h₀ := hall 0 (by norm_num)
    have h₁ := hall 1 (by norm_num)
    have hu₀ : IsUniqueOptimalTreatment (costAwareUtility a c 0) x₀ 0 := by
      rw [isUniqueOptimalTreatment_iff]
      intro t ht
      fin_cases t <;> (try contradiction); norm_num [a, c, x₀, costAwareUtility_apply]
    have hu₁ : IsUniqueOptimalTreatment (costAwareUtility a c 1) x₀ 1 := by
      rw [isUniqueOptimalTreatment_iff]
      intro t ht
      fin_cases t <;> (try contradiction); norm_num [a, c, x₀, costAwareUtility_apply]
    rw [hu₀.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)] at h₀
    rw [hu₁.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _)] at h₁
    exact Fin.zero_ne_one (h₀.symm.trans h₁)

private noncomputable def midpointAffine (T : Type*) :
    ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ) :=
  ((2⁻¹ : ℝ) • LinearMap.fst ℝ (T → ℝ) (T → ℝ) +
    (2⁻¹ : ℝ) • LinearMap.snd ℝ (T → ℝ) (T → ℝ)).toAffineMap

private def costShiftEmbedding (lam_j lam_next : ℝ) (c₀ : T → ℝ) :
    ℝ → (T → ℝ) × (T → ℝ) :=
  fun lam ↦ ((lam_j - lam) • c₀, (lam_next - lam) • c₀)

/-- Sharp positive expressivity of `additiveJointRouter` under query-separable costs
$c_x(t) = c_0(t) + c_1(x)$: when `f_j` and `f_next` match the endpoint utilities at `lam_j` and
`lam_next`, there exist an affine map `L` symmetrically combining both endpoint predictors and a
differentiable embedding `g` of `lam` such that `tempSoftmax τ` of `additiveJointRouter` matches
`tempSoftmax τ` of the true utility (and hence both `IsOptimalTreatment` and `optimalTreatment`)
for all queries `x`, cost sensitivities `lam`, and temperatures `0 < τ`. -/
theorem exists_additiveJointRouter_of_separable_cost [Fintype T] [Nonempty T] [LinearOrder T]
    {a c f_j f_next : X → T → ℝ} {c₀ : T → ℝ} {c₁ : X → ℝ}
    (hc : ∀ x t, c x t = c₀ t + c₁ x) {lam_j lam_next : ℝ}
    (hf_j : f_j = costAwareUtility a c lam_j)
    (hf_next : f_next = costAwareUtility a c lam_next) :
    ∃ (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ)) (g : ℝ → (T → ℝ) × (T → ℝ)),
      Differentiable ℝ g ∧
      ∀ (x : X) (lam : ℝ) ⦃τ : ℝ⦄, 0 < τ →
        tempSoftmax τ (additiveJointRouter L f_j f_next g x lam) =
          tempSoftmax τ (costAwareUtility a c lam x) ∧
        (∀ tStar : T,
          IsOptimalTreatment
            (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t)
            x tStar ↔
            IsOptimalTreatment (costAwareUtility a c lam) x tStar) ∧
        optimalTreatment
          (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t) x =
          optimalTreatment (costAwareUtility a c lam) x := by
  have hg : Differentiable ℝ (costShiftEmbedding lam_j lam_next c₀) :=
    (((differentiable_const lam_j).sub differentiable_id).smul (differentiable_const c₀)).prodMk
      (((differentiable_const lam_next).sub differentiable_id).smul (differentiable_const c₀))
  refine ⟨midpointAffine T, costShiftEmbedding lam_j lam_next c₀, hg, fun x lam τ hτ ↦ ?_⟩
  have hsoft : ∀ q : X,
      tempSoftmax τ
        (additiveJointRouter (midpointAffine T) f_j f_next
          (costShiftEmbedding lam_j lam_next c₀) q lam) =
        tempSoftmax τ (costAwareUtility a c lam q) := by
    intro q
    have hq : additiveJointRouter (midpointAffine T) f_j f_next
        (costShiftEmbedding lam_j lam_next c₀) q lam =
        fun t ↦ costAwareUtility a c lam q t + (lam - 2⁻¹ * (lam_j + lam_next)) * c₁ q := by
      ext t
      simp only [additiveJointRouter_apply, midpointAffine, costShiftEmbedding,
        LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hf_j, hf_next, costAwareUtility_apply, hc q t]
      ring
    rw [hq, tempSoftmax_add_const]
  refine ⟨hsoft x, fun tStar ↦ ?_, ?_⟩
  · simp_rw [hsoft]
    exact isOptimalTreatment_tempSoftmax_iff hτ (costAwareUtility a c lam) x tStar
  · simp_rw [hsoft]
    exact optimalTreatment_tempSoftmax_eq hτ (costAwareUtility a c lam) x

/-- Per-query expressivity of `additiveJointRouter` for arbitrary cost functions `c`: for any
fixed query `x₀ : X` and accurate endpoint predictors `f_j`, `f_next`, there exist an affine map
`L` and a differentiable embedding `g` whose output equals `costAwareUtility a c lam x₀` for all
`lam` and exactly represents the optimal policy under `tempSoftmax τ` for all `0 < τ`. -/
theorem exists_additiveJointRouter_fixed_query [Fintype T] [Nonempty T] [LinearOrder T]
    {a c f_j f_next : X → T → ℝ} (x₀ : X) {lam_j lam_next : ℝ}
    (hf_j : f_j = costAwareUtility a c lam_j)
    (hf_next : f_next = costAwareUtility a c lam_next) :
    ∃ (L : ((T → ℝ) × (T → ℝ)) →ᵃ[ℝ] (T → ℝ)) (g : ℝ → (T → ℝ) × (T → ℝ)),
      Differentiable ℝ g ∧
      ∀ (lam : ℝ) ⦃τ : ℝ⦄, 0 < τ →
        additiveJointRouter L f_j f_next g x₀ lam = costAwareUtility a c lam x₀ ∧
        tempSoftmax τ (additiveJointRouter L f_j f_next g x₀ lam) =
          tempSoftmax τ (costAwareUtility a c lam x₀) ∧
        (∀ tStar : T,
          IsOptimalTreatment
            (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t)
            x₀ tStar ↔
            IsOptimalTreatment (costAwareUtility a c lam) x₀ tStar) ∧
        optimalTreatment
          (fun q t ↦ (tempSoftmax τ (additiveJointRouter L f_j f_next g q lam)).weights t) x₀ =
          optimalTreatment (costAwareUtility a c lam) x₀ := by
  have hg : Differentiable ℝ (costShiftEmbedding lam_j lam_next (c x₀)) :=
    (((differentiable_const lam_j).sub differentiable_id).smul
        (differentiable_const (c x₀))).prodMk
      (((differentiable_const lam_next).sub differentiable_id).smul
        (differentiable_const (c x₀)))
  refine ⟨midpointAffine T, costShiftEmbedding lam_j lam_next (c x₀), hg, fun lam τ hτ ↦ ?_⟩
  have heq : additiveJointRouter (midpointAffine T) f_j f_next
      (costShiftEmbedding lam_j lam_next (c x₀)) x₀ lam = costAwareUtility a c lam x₀ := by
    ext t
    simp only [additiveJointRouter_apply, midpointAffine, costShiftEmbedding,
      LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hf_j, hf_next, costAwareUtility_apply]
    ring
  refine ⟨heq, congrArg (tempSoftmax τ) heq, fun tStar ↦ ?_, ?_⟩
  · rw [isOptimalTreatment_tempSoftmax_iff hτ
      (fun q ↦ additiveJointRouter (midpointAffine T) f_j f_next
        (costShiftEmbedding lam_j lam_next (c x₀)) q lam) x₀ tStar]
    simp_rw [isOptimalTreatment_iff, heq]
  · rw [optimalTreatment_tempSoftmax_eq hτ
      (fun q ↦ additiveJointRouter (midpointAffine T) f_j f_next
        (costShiftEmbedding lam_j lam_next (c x₀)) q lam) x₀,
      optimalTreatment_eq_iff, heq]
    exact (optimalTreatment_eq_iff (Y := costAwareUtility a c lam) (x := x₀)
      (t := optimalTreatment (costAwareUtility a c lam) x₀)).mp rfl

/-- Universal multi-query expressivity via $\lambda$-modulated linear interpolation: for arbitrary
query-dependent accuracy and cost functions `a, c : X → T → ℝ` and `lam_j < lam_next`, applying
`tempSoftmax τ` (`0 < τ`) to `twoModelInterpolator` with accurate endpoint models exactly recovers
the softmax distribution, `IsOptimalTreatment`, and `optimalTreatment` for all `x` and `lam`. -/
theorem twoModelInterpolator_tempSoftmax_optimal_iff [Fintype T] [Nonempty T] [LinearOrder T]
    {lam_j lam_next : ℝ} (h_lt : lam_j < lam_next) {τ : ℝ} (hτ : 0 < τ)
    {a c f_j f_next : X → T → ℝ} (hf_j : f_j = costAwareUtility a c lam_j)
    (hf_next : f_next = costAwareUtility a c lam_next) (x : X) (lam : ℝ) :
    tempSoftmax τ (twoModelInterpolator lam_j lam_next f_j f_next x lam) =
      tempSoftmax τ (costAwareUtility a c lam x) ∧
    (∀ tStar : T,
      IsOptimalTreatment
        (fun q t ↦
          (tempSoftmax τ (twoModelInterpolator lam_j lam_next f_j f_next q lam)).weights t)
        x tStar ↔
        IsOptimalTreatment (costAwareUtility a c lam) x tStar) ∧
    optimalTreatment
      (fun q t ↦
        (tempSoftmax τ (twoModelInterpolator lam_j lam_next f_j f_next q lam)).weights t)
      x = optimalTreatment (costAwareUtility a c lam) x := by
  have hall : ∀ q : X,
      twoModelInterpolator lam_j lam_next f_j f_next q lam = costAwareUtility a c lam q := by
    intro q
    ext t
    exact twoModelInterpolator_eq_costAwareUtility h_lt hf_j hf_next q lam t
  refine ⟨congrArg (tempSoftmax τ) (hall x), fun tStar ↦ ?_, ?_⟩
  · simp_rw [hall]
    exact isOptimalTreatment_tempSoftmax_iff hτ (costAwareUtility a c lam) x tStar
  · simp_rw [hall]
    exact optimalTreatment_tempSoftmax_eq hτ (costAwareUtility a c lam) x

/-- End-to-end grid deployment optimality: when each grid router `f_ind i` matches
`costAwareUtility a c (Λ i)` on a strictly increasing grid `Λ` and each interval router
`f_joint j` is `twoModelInterpolator` between its adjacent grid models, `deployedGridScores`
recovers the exact cost-aware utility, softmax optimal treatment, and zero empirical regret
across the entire grid span `[Λ 0, Λ (Fin.last m)]`. -/
theorem deployedGridScores_optimal_everywhere [Fintype T] [Nonempty T] [LinearOrder T]
    {m n : ℕ} {Λ : Fin (m + 1) → ℝ} (hΛ : StrictMono Λ)
    {a c : X → T → ℝ} {f_ind : Fin (m + 1) → X → T → ℝ} {f_joint : Fin m → X → ℝ → T → ℝ}
    (h_ind : ∀ i : Fin (m + 1), f_ind i = costAwareUtility a c (Λ i))
    (h_joint : ∀ j : Fin m,
      f_joint j =
        twoModelInterpolator (Λ j.castSucc) (Λ j.succ) (f_ind j.castSucc) (f_ind j.succ))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (Λ 0) (Λ (Fin.last m))) (xs : Fin n → X) :
    (∀ x : X, deployedGridScores Λ f_ind f_joint x lam = costAwareUtility a c lam x) ∧
    (∀ ⦃τ : ℝ⦄, 0 < τ → ∀ x : X,
      optimalTreatment
        (fun q t ↦ (tempSoftmax τ (deployedGridScores Λ f_ind f_joint q lam)).weights t)
        x = optimalTreatment (costAwareUtility a c lam) x) ∧
    empiricalRegret xs (costAwareUtility a c lam)
      (fun q ↦ optimalTreatment (fun x' ↦ deployedGridScores Λ f_ind f_joint x' lam) q) = 0 := by
  have hscore : ∀ x : X,
      deployedGridScores Λ f_ind f_joint x lam = costAwareUtility a c lam x := by
    intro x
    rcases mem_grid_or_exists_bracketing_interval hΛ hlam with ⟨i, rfl⟩ | ⟨j, hj, _⟩
    · rw [deployedGridScores_at_grid hΛ, h_ind i]
    · rw [deployedGridScores_at_interval hΛ f_ind f_joint x hj, h_joint j]
      ext t
      exact twoModelInterpolator_eq_costAwareUtility (hΛ Fin.castSucc_lt_succ)
        (h_ind j.castSucc) (h_ind j.succ) x lam t
  refine ⟨hscore, fun τ hτ x ↦ ?_, ?_⟩
  · simp_rw [hscore]
    exact optimalTreatment_tempSoftmax_eq hτ (costAwareUtility a c lam) x
  · simp_rw [hscore]
    rw [empiricalRegret_def]
    simp [utility_optimalTreatment]

/-- Concrete end-to-end three-tier routing instantiation on `X = Bool` and `T = Fin 3` across
grid `Λ = ![0, 1, 2]`: all three candidate models are uniquely optimal on distinct cost regimes
(`0` at `lam = 0`, `1` at `lam = 1`, `2` at `lam = 2`), while `deployedGridScores` achieves zero
interval-endpoint training regret and zero empirical deployment regret for every
`lam ∈ Set.Icc 0 2`. -/
theorem concrete_three_tier_grid_zero_regret :
    ∃ (Λ : Fin 3 → ℝ) (a c : Bool → Fin 3 → ℝ)
      (f_ind : Fin 3 → Bool → Fin 3 → ℝ) (f_joint : Fin 2 → Bool → ℝ → Fin 3 → ℝ),
      StrictMono Λ ∧
      (∀ x t, 0 ≤ a x t ∧ 0 ≤ c x t) ∧
      optimalTreatment (costAwareUtility a c 0) false = 0 ∧
      optimalTreatment (costAwareUtility a c 1) false = 1 ∧
      optimalTreatment (costAwareUtility a c 2) false = 2 ∧
      (∀ j : Fin 2, ∀ xs : Fin 2 → Bool,
        intervalEndpointRegret xs a c (Λ j.castSucc) (Λ j.succ)
          (fun q lam ↦ optimalTreatment (fun x' ↦ f_joint j x' lam) q) = 0) ∧
      ∀ lam ∈ Set.Icc (Λ 0) (Λ (Fin.last 2)), ∀ xs : Fin 2 → Bool,
        empiricalRegret xs (costAwareUtility a c lam)
          (fun q ↦ optimalTreatment (fun x' ↦ deployedGridScores Λ f_ind f_joint x' lam) q) =
            0 := by
  let Λ : Fin 3 → ℝ := ![0, 1, 2]
  let a : Bool → Fin 3 → ℝ := fun b ↦ if b then ![6, 11 / 2, 4] else ![5, 9 / 2, 3]
  let c : Bool → Fin 3 → ℝ := fun _ ↦ ![2, 1, 0]
  let f_ind : Fin 3 → Bool → Fin 3 → ℝ := fun i ↦ costAwareUtility a c (Λ i)
  let f_joint : Fin 2 → Bool → ℝ → Fin 3 → ℝ := fun j ↦
    twoModelInterpolator (Λ j.castSucc) (Λ j.succ) (f_ind j.castSucc) (f_ind j.succ)
  have hΛ : StrictMono Λ := by
    intro i₁ i₂ hlt
    fin_cases i₁ <;> fin_cases i₂ <;> simp [Λ] at hlt ⊢
  have hu₀ : IsUniqueOptimalTreatment (costAwareUtility a c 0) false 0 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [a, c, costAwareUtility_apply]
  have hu₁ : IsUniqueOptimalTreatment (costAwareUtility a c 1) false 1 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [a, c, costAwareUtility_apply]
  have hu₂ : IsUniqueOptimalTreatment (costAwareUtility a c 2) false 2 := by
    rw [isUniqueOptimalTreatment_iff]
    intro t ht
    fin_cases t <;> (try contradiction) <;> norm_num [a, c, costAwareUtility_apply]
  refine ⟨Λ, a, c, f_ind, f_joint, hΛ, ?_,
    hu₀.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _),
    hu₁.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _),
    hu₂.eq_of_isOptimalTreatment (isOptimalTreatment_optimalTreatment _ _), ?_, ?_⟩
  · intro b t
    cases b <;> fin_cases t <;> norm_num [a, c]
  · intro j xs
    have hlt : Λ j.castSucc < Λ j.succ := hΛ Fin.castSucc_lt_succ
    have hj_eq : ∀ lam, (fun x' ↦ f_joint j x' lam) = costAwareUtility a c lam := by
      intro lam
      ext x' t
      exact twoModelInterpolator_eq_costAwareUtility hlt rfl rfl x' lam t
    rw [intervalEndpointRegret_def]
    simp_rw [hj_eq, empiricalRegret_def]
    simp [utility_optimalTreatment]
  · intro lam hlam xs
    exact (deployedGridScores_optimal_everywhere hΛ (fun _ ↦ rfl) (fun _ ↦ rfl) hlam xs).2.2

end ArchitectureExpressivity

end Papers.arxiv_2505_16037
