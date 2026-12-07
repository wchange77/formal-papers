module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Chiariotti, Andrea Zanella, "A
   Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning",
   arXiv:2508.19141 (v1), https://arxiv.org/abs/2508.19141. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19141.Defs
public import PaperLib.Optimization.GameTheory.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): Discrete Best Response & Threshold Optimality

Formalization of the discrete best-response characterization and threshold-policy reduction for
push-based Goal-Oriented Medium Access (GoMA).

## Main declarations

- `bestResponseThreshold`: closed-form best-response threshold $\theta_n^*(\mathbf{x}_{-n})$
  from Equation (10).
- `expectedReward_update_sub_eq`, `expectedReward_update_indiff_at_threshold`: exact marginal
  reward difference identity and threshold boundary indifference when $\theta_n^* \in V$.
- `isBestResponseOn_thresholdStrategy_bestResponseThreshold`: Theorem 2 establishing that the
  threshold policy $x^*_{n,v} = \mathbf{1}_{v > \theta_n^*(\mathbf{x}_{-n})}$ solves the
  constrained best-response problem (P2) whenever $\zeta_n > 0$.
- `isBestResponseOn_of_otherSilenceProb_eq_zero`, `exists_thresholdStrategy_isBestResponseOn`:
  degenerate $\zeta_n = 0$ best-response characterization and unconditional existence of a
  constrained best-response threshold strategy for every profile.
- `exists_thresholdProfile_ge_expectedReward`, `exists_mem_V_eq_thresholdStrategy_on`,
  `exists_mem_insert_eq_thresholdStrategy_on`, `exists_thresholdProfile_mem_pi_ge_expectedReward`,
  `exists_thresholdProfile_mem_insert_ge_expectedReward`,
  `isMaxOn_expectedReward_of_isMaxOn_thresholdProfile`,
  `isNashEquilibriumOn_of_isMaxOn_thresholdProfile`,
  `isNashEquilibriumOn_of_isMaxOn_finset_grid`, `isNashEquilibriumOn_of_isMaxOn_insert_below`,
  `exists_cor21_counterexample_without_zero`: Corollary 2.1 showing that any global maximizer of
  the threshold-restricted objective (P3) over a dominating threshold grid maximizes expected
  reward over the full strategy box $[0, 1]^{|\mathcal{N}| \times |V|}$ and forms a constrained
  pure Nash equilibrium, together with a formal counterexample when $0 \notin V$.
- `thresholdBestResponse`, `bestResponseThreshold_thresholdProfile_eq`: closed-form
  best-response threshold $\theta_n^*(\boldsymbol{\theta}_{-n})$ under threshold profiles from
  Equation (11).

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section III-A
  (`sec:solution`), Problem (P2) (`prob:discrete_br`), Theorem 2
  (`th:best_response_threshold`), Equation (10) (`eq:theta_discrete`), Corollary 2.1
  (`cor:threshold`), Problem (P3) (`prob:discrete_thresh`), and Equation (11)
  (`eq:theta_thresh_discrete`).

## Formalization Notes

- Problem (P3) (`prob:discrete_thresh`, line 344) restricts thresholds to
  $\boldsymbol{\theta} \in \mathcal{V}^{|\mathcal{N}|}$ with $x_{n,v} = \mathbf{1}_{v > \theta_n}$.
  When $0 \notin \mathcal{V}$ (or more generally when $\mathcal{V}$ contains no threshold strictly
  below $\min \mathcal{V}$), every $\theta_n \in \mathcal{V}$ forces $x_{n, \min \mathcal{V}} = 0$,
  omitting the all-transmit policy and causing Corollary 2.1 over $\mathcal{V}^{|\mathcal{N}|}$ to
  fail even for $\mathcal{V} \subset (0, \infty)$ and $\psi = 0$
  (`exists_cor21_counterexample_without_zero`, on $\mathcal{V} = \{1, 2\}$ with
  $p_{\cdot, 1} = 9/10$, $p_{\cdot, 2} = 1/10$). Adjoining any sub-minimum threshold
  $\theta_{\bot} < \min \mathcal{V}$ restores Corollary 2.1 unconditionally over
  $(\{\theta_{\bot}\} \cup \mathcal{V})^{|\mathcal{N}|}$ without assuming $0 \in \mathcal{V}$,
  $\mathcal{V} \subseteq [0, \infty)$, or $\psi \ge 0$
  (`exists_thresholdProfile_mem_insert_ge_expectedReward`,
  `isNashEquilibriumOn_of_isMaxOn_insert_below`), while `isNashEquilibriumOn_of_isMaxOn_finset_grid`
  recovers the literal $\mathcal{V}^{|\mathcal{N}|}$ statement under $0 \in \mathcal{V}$,
  $\mathcal{V} \subseteq [0, \infty)$, and $\psi \ge 0$.
-/

public section

namespace Papers.arxiv_2508_19141

open scoped BigOperators

section ClosedFormThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form best-response threshold $\theta_n^*(\mathbf{x}_{-n})$ for node `n` against
strategy profile `x` from Equation (10):
$$\theta_n^*(\mathbf{x}_{-n}) = \sum_{m \neq n} \frac{\sum_{u \in V} u p_{m,u} x_{m,u}}
{1 - \bar{x}_m} + \frac{\psi}{\zeta_n}.$$ -/
@[expose] noncomputable def bestResponseThreshold (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) : ℝ :=
  (∑ m ∈ Finset.univ.erase n,
    (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m))) +
    ψ / otherSilenceProb V p x n

/-- Definitional equation for `bestResponseThreshold`. -/
theorem bestResponseThreshold_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) :
    bestResponseThreshold V p ψ x n =
      (∑ m ∈ Finset.univ.erase n,
        (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m))) +
        ψ / otherSilenceProb V p x n :=
  rfl

/-- Inner-sum form of `bestResponseThreshold` matching Equation (10) verbatim:
$$\theta_n^*(\mathbf{x}_{-n}) = \sum_{m \neq n} \sum_{u \in V}
\frac{u p_{m,u} x_{m,u}}{1 - \bar{x}_m} + \frac{\psi}{\zeta_n}.$$ -/
theorem bestResponseThreshold_eq_sum_div (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) :
    bestResponseThreshold V p ψ x n =
      (∑ m ∈ Finset.univ.erase n,
        ∑ u ∈ V, u * p m u * x m u / (1 - expectedTxProb V (p m) (x m))) +
        ψ / otherSilenceProb V p x n := by
  rw [bestResponseThreshold_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← div_eq_mul_inv]

/-- Strict positivity of `otherSilenceProb V p x n` whenever every other node `m ≠ n` has
average transmission probability strictly less than `1`. -/
theorem otherSilenceProb_pos_of_expectedTxProb_lt_one {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {x : ι → ℝ → ℝ} {n : ι}
    (hlt : ∀ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m) < 1) :
    0 < otherSilenceProb V p x n := by
  rw [otherSilenceProb_def]
  exact Finset.prod_pos fun m hm ↦ sub_pos.mpr (hlt m hm)

/-- Nonnegativity of `bestResponseThreshold` when VoI values are nonnegative, the transmission
cost satisfies `0 ≤ ψ`, `p` is a valid PMF family, `x` lies in `strategyBox`, and
`0 < otherSilenceProb V p x n`. -/
theorem bestResponseThreshold_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} {ψ : ℝ}
    {x : ι → ℝ → ℝ} {n : ι}
    (hV : ∀ v ∈ V, 0 ≤ v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hx : ∀ m, ∀ v ∈ V, 0 ≤ x m v ∧ x m v ≤ 1)
    (hψ : 0 ≤ ψ) (hζ : 0 < otherSilenceProb V p x n) :
    0 ≤ bestResponseThreshold V p ψ x n := by
  rw [bestResponseThreshold_def]
  refine add_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (div_nonneg hψ hζ.le)
  refine div_nonneg ?_ (sub_nonneg.mpr (expectedTxProb_le_one (hp_nonneg m) (hp_sum m) (hx m)))
  exact Finset.sum_nonneg fun u hu ↦
    mul_nonneg (mul_nonneg (hV u hu) (hp_nonneg m u hu)) (hx m u hu).1

/-- Factorization of the interference coefficient in `expectedReward_update_eq`: when
$\zeta_n \neq 0$, the sum over $m \neq n$ of expected successful VoI per unit of $1 - \bar{x}_n$
equals $\zeta_n \sum_{m \neq n} \frac{\sum_{u \in V} u p_{m,u} x_{m,u}}{1 - \bar{x}_m}$. -/
private lemma interferenceCoeff_eq_mul_sum (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (hζ : otherSilenceProb V p x n ≠ 0) :
    (∑ m ∈ Finset.univ.erase n,
      ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
        (1 - expectedTxProb V (p l) (x l))) * p m u * x m u) =
      otherSilenceProb V p x n *
        ∑ m ∈ Finset.univ.erase n,
          (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  have hfac : otherSilenceProb V p x n =
      (1 - expectedTxProb V (p m) (x m)) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) := by
    rw [otherSilenceProb_eq_mul_of_ne V p x hmn.symm, Finset.erase_right_comm]
  have hm_ne : 1 - expectedTxProb V (p m) (x m) ≠ 0 := by
    intro h0
    apply hζ
    rw [hfac, h0, zero_mul]
  have hprod_eq :
      ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) =
        otherSilenceProb V p x n / (1 - expectedTxProb V (p m) (x m)) := by
    rw [eq_div_iff hm_ne, mul_comm, ← hfac]
  rw [hprod_eq]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Affine expansion of `expectedReward V p ψ (Function.update x n f)` in terms of
`bestResponseThreshold V p ψ x n` whenever $\zeta_n \neq 0$. -/
theorem expectedReward_update_eq_threshold_form (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (f : ℝ → ℝ) (hζ : otherSilenceProb V p x n ≠ 0) :
    expectedReward V p ψ (Function.update x n f) =
      ((∑ m ∈ Finset.univ.erase n,
          (∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
              (1 - expectedTxProb V (p l) (x l))) * p m u * x m u)) -
        ψ * ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m)) +
      ∑ v ∈ V,
        otherSilenceProb V p x n * (v - bestResponseThreshold V p ψ x n) * p n v * f v := by
  rw [expectedReward_update_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [interferenceCoeff_eq_mul_sum V p x n hζ, bestResponseThreshold_def]
  have hψ : ψ = otherSilenceProb V p x n * (ψ / otherSilenceProb V p x n) :=
    (mul_div_cancel₀ ψ hζ).symm
  calc
    (v * otherSilenceProb V p x n -
        otherSilenceProb V p x n *
          ∑ m ∈ Finset.univ.erase n,
            (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m)) -
        ψ) * p n v * f v
      = (v * otherSilenceProb V p x n -
          otherSilenceProb V p x n *
            ∑ m ∈ Finset.univ.erase n,
              (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m)) -
          otherSilenceProb V p x n * (ψ / otherSilenceProb V p x n)) * p n v * f v := by
        nth_rw 1 [hψ]
    _ = otherSilenceProb V p x n *
          (v -
            ((∑ m ∈ Finset.univ.erase n,
              (∑ u ∈ V, u * p m u * x m u) / (1 - expectedTxProb V (p m) (x m))) +
              ψ / otherSilenceProb V p x n)) * p n v * f v := by
        ring

/-- Exact marginal reward identity comparing two candidate strategies `f` and `g` for node `n`:
$$\mathbb{E}[R \mid (f, \mathbf{x}_{-n})] - \mathbb{E}[R \mid (g, \mathbf{x}_{-n})] =
\sum_{v \in V} \zeta_n (v - \theta_n^*(\mathbf{x}_{-n})) p_{n,v} (f(v) - g(v)).$$ -/
theorem expectedReward_update_sub_eq (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (f g : ℝ → ℝ) (hζ : otherSilenceProb V p x n ≠ 0) :
    expectedReward V p ψ (Function.update x n f) -
      expectedReward V p ψ (Function.update x n g) =
      ∑ v ∈ V,
        otherSilenceProb V p x n * (v - bestResponseThreshold V p ψ x n) *
          p n v * (f v - g v) := by
  rw [expectedReward_update_eq_threshold_form V p ψ x n f hζ,
      expectedReward_update_eq_threshold_form V p ψ x n g hζ]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Boundary indifference at the threshold (proof of Theorem 2): when $\zeta_n \neq 0$, any two
strategies `f` and `g` for node `n` agreeing on `V \ {bestResponseThreshold V p ψ x n}` yield the
exact same expected reward, even if `bestResponseThreshold V p ψ x n ∈ V`. -/
theorem expectedReward_update_indiff_at_threshold (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) {f g : ℝ → ℝ} (hζ : otherSilenceProb V p x n ≠ 0)
    (hagree : ∀ v ∈ V, v ≠ bestResponseThreshold V p ψ x n → f v = g v) :
    expectedReward V p ψ (Function.update x n f) =
      expectedReward V p ψ (Function.update x n g) := by
  rw [← sub_eq_zero, expectedReward_update_sub_eq V p ψ x n f g hζ]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  by_cases hvθ : v = bestResponseThreshold V p ψ x n
  · simp [hvθ]
  · simp [hagree v hv hvθ]

/-- **Theorem 2 (`th:best_response_threshold`)**: when $\zeta_n > 0$ and node `n`'s PMF `p n` is
nonnegative on `V`, the deterministic threshold strategy
$x^*_{n,v} = \mathbf{1}_{v > \theta_n^*(\mathbf{x}_{-n})}$ is a constrained best response for
node `n` on `strategyBox ι V`. -/
theorem isBestResponseOn_thresholdStrategy_bestResponseThreshold {V : Finset ℝ}
    {p : ι → ℝ → ℝ} (ψ : ℝ) {x : ι → ℝ → ℝ} {n : ι}
    (hp : ∀ v ∈ V, 0 ≤ p n v) (hζ : 0 < otherSilenceProb V p x n) :
    GameTheory.IsBestResponseOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y) n x
      (thresholdStrategy (bestResponseThreshold V p ψ x n)) := by
  refine ⟨thresholdStrategy_mem_strategyBox V n _, fun g hg ↦ ?_⟩
  dsimp only
  rw [← sub_nonneg, expectedReward_update_sub_eq V p ψ x n _ g hζ.ne']
  refine Finset.sum_nonneg fun v hv ↦ ?_
  set θ : ℝ := bestResponseThreshold V p ψ x n
  have hsign : 0 ≤ (v - θ) * (thresholdStrategy θ v - g v) := by
    by_cases hvθ : θ < v
    · rw [thresholdStrategy_of_lt hvθ]
      exact mul_nonneg (sub_nonneg.mpr hvθ.le) (sub_nonneg.mpr (hg v hv).2)
    · have hvle : v ≤ θ := not_lt.mp hvθ
      rw [thresholdStrategy_of_le hvle]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hvle) (sub_nonpos.mpr (hg v hv).1)
  have hprod :
      0 ≤ otherSilenceProb V p x n * p n v * ((v - θ) * (thresholdStrategy θ v - g v)) :=
    mul_nonneg (mul_nonneg hζ.le (hp v hv)) hsign
  calc
    0 ≤ otherSilenceProb V p x n * p n v * ((v - θ) * (thresholdStrategy θ v - g v)) := hprod
    _ = otherSilenceProb V p x n * (v - θ) * p n v * (thresholdStrategy θ v - g v) := by ring

/-- Degenerate $\zeta_n = 0$ case: when all other nodes already block the channel
($\zeta_n = 0$), VoI values are nonnegative, and $0 \le \psi$, any threshold
$\theta_{\mathrm{top}}$ upper-bounding `V` induces the all-zero strategy and is a constrained
best response. -/
theorem isBestResponseOn_of_otherSilenceProb_eq_zero {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {x : ι → ℝ → ℝ} {n : ι} {θ_top : ℝ}
    (hV : ∀ v ∈ V, 0 ≤ v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hx : ∀ m, ∀ v ∈ V, 0 ≤ x m v ∧ x m v ≤ 1)
    (hψ : 0 ≤ ψ) (hζ : otherSilenceProb V p x n = 0)
    (htop : ∀ v ∈ V, v ≤ θ_top) :
    GameTheory.IsBestResponseOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y) n x
      (thresholdStrategy θ_top) := by
  refine ⟨thresholdStrategy_mem_strategyBox V n θ_top, fun g hg ↦ ?_⟩
  dsimp only
  rw [expectedReward_update_eq, expectedReward_update_eq, hζ]
  simp only [mul_zero, zero_sub]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [thresholdStrategy_of_le (htop v hv), mul_zero]
  set A : ℝ := ∑ m ∈ Finset.univ.erase n,
    ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
      (1 - expectedTxProb V (p l) (x l))) * p m u * x m u
  have hA : 0 ≤ A := by
    refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun u hu ↦ ?_
    have hprod :
        0 ≤ ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) :=
      Finset.prod_nonneg fun l _ ↦
        sub_nonneg.mpr (expectedTxProb_le_one (hp_nonneg l) (hp_sum l) (hx l))
    exact mul_nonneg (mul_nonneg (mul_nonneg (hV u hu) hprod) (hp_nonneg m u hu)) (hx m u hu).1
  have hcoeff : -A - ψ ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hcoeff (hp_nonneg n v hv)) (hg v hv).1

/-- Unconditional existence of a constrained best-response threshold strategy for every node `n`
against any feasible strategy profile `x ∈ Set.pi Set.univ (strategyBox ι V)`. -/
theorem exists_thresholdStrategy_isBestResponseOn {V : Finset ℝ}
    {p : ι → ℝ → ℝ} (ψ : ℝ) {x : ι → ℝ → ℝ}
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) (n : ι) :
    ∃ θ : ℝ,
      GameTheory.IsBestResponseOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y) n x
        (thresholdStrategy θ) := by
  have hx' : ∀ m, ∀ v ∈ V, 0 ≤ x m v ∧ x m v ≤ 1 := fun m ↦ hx m trivial
  have hζ_nonneg : 0 ≤ otherSilenceProb V p x n :=
    otherSilenceProb_nonneg hp_nonneg hp_sum hx' n
  rcases lt_or_eq_of_le hζ_nonneg with hζ_pos | hζ_zero
  · exact ⟨bestResponseThreshold V p ψ x n,
      isBestResponseOn_thresholdStrategy_bestResponseThreshold ψ (hp_nonneg n) hζ_pos⟩
  · set A : ℝ := ∑ m ∈ Finset.univ.erase n,
      ∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
        (1 - expectedTxProb V (p l) (x l))) * p m u * x m u
    by_cases hAψ : 0 ≤ A + ψ
    · refine ⟨if hV : V.Nonempty then V.max' hV else 0,
        thresholdStrategy_mem_strategyBox V n _, fun g hg ↦ ?_⟩
      dsimp only
      rw [expectedReward_update_eq, expectedReward_update_eq, ← hζ_zero]
      simp only [mul_zero, zero_sub]
      refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
      have hvle : v ≤ if hV : V.Nonempty then V.max' hV else 0 := by
        have hne : V.Nonempty := ⟨v, hv⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.le_max' V v hv
      rw [thresholdStrategy_of_le hvle, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp_nonneg n v hv)) (hg v hv).1
    · push Not at hAψ
      refine ⟨(if hV : V.Nonempty then V.min' hV else 0) - 1,
        thresholdStrategy_mem_strategyBox V n _, fun g hg ↦ ?_⟩
      dsimp only
      rw [expectedReward_update_eq, expectedReward_update_eq, ← hζ_zero]
      simp only [mul_zero, zero_sub]
      refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
      have hvlt : (if hV : V.Nonempty then V.min' hV else 0) - 1 < v := by
        have hne : V.Nonempty := ⟨v, hv⟩
        simp only [hne, ↓reduceDIte]
        have hmin : V.min' hne ≤ v := Finset.min'_le V v hv
        linarith
      rw [thresholdStrategy_of_lt hvlt, mul_one]
      have hpos : 0 ≤ -A - ψ := by linarith
      calc
        (-A - ψ) * p n v * g v ≤ (-A - ψ) * p n v * 1 :=
          mul_le_mul_of_nonneg_left (hg v hv).2 (mul_nonneg hpos (hp_nonneg n v hv))
        _ = (-A - ψ) * p n v := mul_one _

end ClosedFormThreshold

section CorollaryThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generic coordinatewise best-response replacement lifting a per-node threshold best-response
selector on `T : Set ℝ` to a full threshold profile in `Set.pi Set.univ (fun _ ↦ T)` whose
expected reward dominates `expectedReward V p ψ x`. -/
private lemma exists_thresholdProfile_mem_of_nodeStep {V : Finset ℝ} {p : ι → ℝ → ℝ}
    {ψ : ℝ} {x : ι → ℝ → ℝ} (T : Set ℝ) (hx : x ∈ Set.pi Set.univ (strategyBox ι V))
    (hnode : ∀ (y : ι → ℝ → ℝ) (n : ι), y ∈ Set.pi Set.univ (strategyBox ι V) →
      ∃ θn ∈ T, GameTheory.IsBestResponseOn (strategyBox ι V)
        (fun _ z ↦ expectedReward V p ψ z) n y (thresholdStrategy θn)) :
    ∃ θ ∈ Set.pi Set.univ (fun _ : ι ↦ T),
      expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ := by
  have hstep : ∀ s : Finset ι,
      ∃ (y : ι → ℝ → ℝ) (θ : ι → ℝ),
        y ∈ Set.pi Set.univ (strategyBox ι V) ∧
        (∀ i ∈ s, θ i ∈ T ∧ y i = thresholdStrategy (θ i)) ∧
        expectedReward V p ψ x ≤ expectedReward V p ψ y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨x, fun _ ↦ 0, hx, fun _ hi ↦ absurd hi (Finset.notMem_empty _), le_rfl⟩
    | @insert n s hn ih =>
      obtain ⟨y, θ, hy_mem, hy_eq, hy_le⟩ := ih
      obtain ⟨θn, hθnT, hbr⟩ := hnode y n hy_mem
      refine ⟨Function.update y n (thresholdStrategy θn), Function.update θ n θn, ?_, ?_, ?_⟩
      · intro i _
        by_cases hin : i = n
        · subst hin
          simpa only [Function.update_self] using thresholdStrategy_mem_strategyBox V i θn
        · simpa only [Function.update_of_ne hin] using hy_mem i trivial
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [Function.update_self]
          exact ⟨hθnT, trivial⟩
        · have hin : i ≠ n := fun h ↦ hn (h ▸ his)
          simp only [Function.update_of_ne hin]
          exact hy_eq i his
      · have hle_upd :
            expectedReward V p ψ y ≤
              expectedReward V p ψ (Function.update y n (thresholdStrategy θn)) := by
          have h := hbr.le (hy_mem n trivial)
          simpa only [Function.update_eq_self] using h
        exact hy_le.trans hle_upd
  obtain ⟨y, θ, _, hy_eq, hy_le⟩ := hstep Finset.univ
  have hy_prof : y = thresholdProfile θ := by
    funext i
    exact (hy_eq i (Finset.mem_univ i)).2
  refine ⟨θ, fun i _ ↦ (hy_eq i (Finset.mem_univ i)).1, ?_⟩
  rw [thresholdExpectedReward_def, ← hy_prof]
  exact hy_le

/-- Iterative best-response replacement across all players: for any feasible strategy profile
`x ∈ Set.pi Set.univ (strategyBox ι V)`, there exists a threshold vector `θ : ι → ℝ` whose
induced `thresholdProfile θ` achieves expected reward at least `expectedReward V p ψ x`. -/
theorem exists_thresholdProfile_ge_expectedReward {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {x : ι → ℝ → ℝ}
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    ∃ θ : ι → ℝ, expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ := by
  obtain ⟨θ, _, hle⟩ :=
    exists_thresholdProfile_mem_of_nodeStep Set.univ hx fun y n hy ↦ by
      obtain ⟨θn, hbr⟩ := exists_thresholdStrategy_isBestResponseOn ψ hp_nonneg hp_sum hy n
      exact ⟨θn, Set.mem_univ θn, hbr⟩
  exact ⟨θ, hle⟩

/-- Finite-grid discretization of a threshold: whenever `v₀ ∈ V` satisfies `v₀ ≤ θ`, there exists
`θ' ∈ V` (namely $\max \{v \in V \mid v \le \theta\}$) inducing the exact same binary threshold
decisions as `θ` at every point `v ∈ V`. -/
theorem exists_mem_V_eq_thresholdStrategy_on {V : Finset ℝ} {v₀ θ : ℝ}
    (hv₀ : v₀ ∈ V) (hθ : v₀ ≤ θ) :
    ∃ θ' ∈ V, ∀ v ∈ V, thresholdStrategy θ v = thresholdStrategy θ' v := by
  classical
  let S : Finset ℝ := V.filter (fun v ↦ v ≤ θ)
  have hS : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hθ⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).1, fun v hv ↦ ?_⟩
  have hmax_le : S.max' hS ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hiff : v ≤ θ ↔ v ≤ S.max' hS :=
    ⟨fun h ↦ Finset.le_max' S v (Finset.mem_filter.mpr ⟨hv, h⟩), fun h ↦ h.trans hmax_le⟩
  by_cases hvθ : v ≤ θ
  · rw [thresholdStrategy_of_le hvθ, thresholdStrategy_of_le (hiff.mp hvθ)]
  · have hlt1 : θ < v := not_le.mp hvθ
    have hlt2 : S.max' hS < v := not_le.mp (fun h ↦ hvθ (hiff.mpr h))
    rw [thresholdStrategy_of_lt hlt1, thresholdStrategy_of_lt hlt2]

/-- Finite-grid discretization of any real threshold `θ` onto `insert θ_bot V` whenever
`θ_bot < v` for every `v ∈ V`: either `θ < v` for every `v ∈ V` (so `θ_bot` agrees with `θ`
on `V`), or some `v₀ ∈ V` satisfies `v₀ ≤ θ` (in which case `exists_mem_V_eq_thresholdStrategy_on`
yields a representative in `V`). -/
theorem exists_mem_insert_eq_thresholdStrategy_on {V : Finset ℝ} {θ_bot : ℝ}
    (hbot : ∀ v ∈ V, θ_bot < v) (θ : ℝ) :
    ∃ θ' ∈ insert θ_bot V, ∀ v ∈ V, thresholdStrategy θ v = thresholdStrategy θ' v := by
  by_cases hex : ∃ v₀ ∈ V, v₀ ≤ θ
  · obtain ⟨v₀, hv₀, hle⟩ := hex
    obtain ⟨θ', hθ'V, hagree⟩ := exists_mem_V_eq_thresholdStrategy_on hv₀ hle
    exact ⟨θ', Finset.mem_insert_of_mem hθ'V, hagree⟩
  · refine ⟨θ_bot, Finset.mem_insert_self θ_bot V, fun v hv ↦ ?_⟩
    push Not at hex
    rw [thresholdStrategy_of_lt (hex v hv), thresholdStrategy_of_lt (hbot v hv)]

/-- When `0 ∈ V`, all VoI values in `V` are nonnegative, and `0 ≤ ψ`, every feasible strategy
profile `x ∈ Set.pi Set.univ (strategyBox ι V)` is dominated in expected reward by a threshold
profile `θ ∈ Set.pi Set.univ (fun _ ↦ (V : Set ℝ))` with all thresholds chosen in `V`. -/
theorem exists_thresholdProfile_mem_pi_ge_expectedReward {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {x : ι → ℝ → ℝ}
    (h0V : (0 : ℝ) ∈ V) (hV : ∀ v ∈ V, 0 ≤ v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hψ : 0 ≤ ψ) (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    ∃ θ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)),
      expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ := by
  refine exists_thresholdProfile_mem_of_nodeStep (V : Set ℝ) hx fun y n hy ↦ ?_
  have hy' : ∀ m, ∀ v ∈ V, 0 ≤ y m v ∧ y m v ≤ 1 := fun m ↦ hy m trivial
  have hζ_nonneg : 0 ≤ otherSilenceProb V p y n :=
    otherSilenceProb_nonneg hp_nonneg hp_sum hy' n
  rcases lt_or_eq_of_le hζ_nonneg with hζ_pos | hζ_zero
  · have hθ_nonneg : 0 ≤ bestResponseThreshold V p ψ y n :=
      bestResponseThreshold_nonneg hV hp_nonneg hp_sum hy' hψ hζ_pos
    obtain ⟨θn, hθnV, hagree⟩ := exists_mem_V_eq_thresholdStrategy_on h0V hθ_nonneg
    have hbr0 :=
      isBestResponseOn_thresholdStrategy_bestResponseThreshold ψ (hp_nonneg n) hζ_pos
    refine ⟨θn, hθnV, thresholdStrategy_mem_strategyBox V n θn, fun g hg ↦ ?_⟩
    dsimp only
    have heq_upd :
        expectedReward V p ψ (Function.update y n (thresholdStrategy θn)) =
          expectedReward V p ψ
            (Function.update y n (thresholdStrategy (bestResponseThreshold V p ψ y n))) :=
      expectedReward_update_indiff_at_threshold V p ψ y n hζ_pos.ne'
        fun v hv _ ↦ (hagree v hv).symm
    rw [heq_upd]
    exact hbr0.le hg
  · have hne : V.Nonempty := ⟨0, h0V⟩
    refine ⟨V.max' hne, Finset.max'_mem V hne, ?_⟩
    exact isBestResponseOn_of_otherSilenceProb_eq_zero hV hp_nonneg hp_sum hy' hψ
      hζ_zero.symm (fun v hv ↦ Finset.le_max' V v hv)

/-- Updating node `n`'s strategy with two functions agreeing pointwise on `V` yields the exact
same expected reward. -/
private lemma expectedReward_update_eq_of_eqOn (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) {f g : ℝ → ℝ} (hfg : ∀ v ∈ V, f v = g v) :
    expectedReward V p ψ (Function.update x n f) =
      expectedReward V p ψ (Function.update x n g) := by
  rw [expectedReward_update_eq, expectedReward_update_eq]
  congr 1
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hfg v hv]

/-- Unconditional threshold-grid domination over `(insert θ_bot V)^ι`: for any sub-minimum
threshold `θ_bot` (`∀ v ∈ V, θ_bot < v`), any valid PMF family `p`, and any cost `ψ : ℝ`
(without assuming `0 ∈ V`, `0 ≤ v`, or `0 ≤ ψ`), every feasible profile
`x ∈ Set.pi Set.univ (strategyBox ι V)` is dominated in expected reward by a threshold profile
with thresholds chosen in `insert θ_bot V`. -/
theorem exists_thresholdProfile_mem_insert_ge_expectedReward {V : Finset ℝ} {θ_bot : ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {x : ι → ℝ → ℝ}
    (hbot : ∀ v ∈ V, θ_bot < v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hx : x ∈ Set.pi Set.univ (strategyBox ι V)) :
    ∃ θ ∈ Set.pi Set.univ (fun _ : ι ↦ (insert θ_bot V : Set ℝ)),
      expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ := by
  refine exists_thresholdProfile_mem_of_nodeStep (insert θ_bot V : Set ℝ) hx fun y n hy ↦ ?_
  obtain ⟨θ0, hbr⟩ := exists_thresholdStrategy_isBestResponseOn ψ hp_nonneg hp_sum hy n
  obtain ⟨θn, hθn_mem, hagree⟩ := exists_mem_insert_eq_thresholdStrategy_on hbot θ0
  have hθn_set : θn ∈ (insert θ_bot V : Set ℝ) := by
    rcases Finset.mem_insert.mp hθn_mem with rfl | hiV
    · exact Set.mem_insert _ (V : Set ℝ)
    · exact Set.mem_insert_of_mem θ_bot (Finset.mem_coe.mpr hiV)
  refine ⟨θn, hθn_set, thresholdStrategy_mem_strategyBox V n θn, fun g hg ↦ ?_⟩
  dsimp only
  rw [expectedReward_update_eq_of_eqOn V p ψ y n fun v hv ↦ (hagree v hv).symm]
  exact hbr.le hg

/-- If `T : Set (ι → ℝ)` dominates every feasible strategy profile in expected reward and
`θ* ∈ T` maximizes `thresholdExpectedReward V p ψ` on `T`, then `thresholdProfile θ*` maximizes
`expectedReward V p ψ` over the entire continuous strategy box
`Set.pi Set.univ (strategyBox ι V)`. -/
theorem isMaxOn_expectedReward_of_isMaxOn_thresholdProfile {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {T : Set (ι → ℝ)} {θ_star : ι → ℝ}
    (hdom : ∀ x ∈ Set.pi Set.univ (strategyBox ι V),
      ∃ θ ∈ T, expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ)
    (hmax : ∀ θ ∈ T, thresholdExpectedReward V p ψ θ ≤ thresholdExpectedReward V p ψ θ_star) :
    ∀ x ∈ Set.pi Set.univ (strategyBox ι V),
      expectedReward V p ψ x ≤ expectedReward V p ψ (thresholdProfile θ_star) := by
  intro x hx
  obtain ⟨θ, hθT, hle⟩ := hdom x hx
  exact hle.trans ((hmax θ hθT).trans (le_of_eq (thresholdExpectedReward_def V p ψ θ_star)))

/-- Under the hypotheses of `isMaxOn_expectedReward_of_isMaxOn_thresholdProfile`,
`thresholdProfile θ*` is a constrained pure Nash equilibrium of the full discrete GoMA game on
`strategyBox ι V`. -/
theorem isNashEquilibriumOn_of_isMaxOn_thresholdProfile {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {T : Set (ι → ℝ)} {θ_star : ι → ℝ}
    (hdom : ∀ x ∈ Set.pi Set.univ (strategyBox ι V),
      ∃ θ ∈ T, expectedReward V p ψ x ≤ thresholdExpectedReward V p ψ θ)
    (hmax : ∀ θ ∈ T, thresholdExpectedReward V p ψ θ ≤ thresholdExpectedReward V p ψ θ_star) :
    GameTheory.IsNashEquilibriumOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y)
      (thresholdProfile θ_star) := by
  have hglobal := isMaxOn_expectedReward_of_isMaxOn_thresholdProfile hdom hmax
  refine ⟨fun i ↦ thresholdStrategy_mem_strategyBox V i (θ_star i), fun i f hf ↦ ?_⟩
  refine hglobal (Function.update (thresholdProfile θ_star) i f) fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simpa only [Function.update_self] using hf
  · simp only [Function.update_of_ne hji]
    exact thresholdStrategy_mem_strategyBox V j (θ_star j)

/-- Specialization to the finite threshold grid $V^{\mathcal{N}}$: any
$\boldsymbol{\theta}^* \in V^{\mathcal{N}}$ maximizing `thresholdExpectedReward V p ψ` on
$V^{\mathcal{N}}$ yields a constrained pure Nash equilibrium on the full continuous box
`strategyBox ι V` whenever `0 ∈ V`, `V ⊆ [0, ∞)`, and `0 ≤ ψ`. -/
theorem isNashEquilibriumOn_of_isMaxOn_finset_grid {V : Finset ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {θ_star : ι → ℝ}
    (h0V : (0 : ℝ) ∈ V) (hV : ∀ v ∈ V, 0 ≤ v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hψ : 0 ≤ ψ)
    (hmax : ∀ θ ∈ Set.pi Set.univ (fun _ : ι ↦ (V : Set ℝ)),
      thresholdExpectedReward V p ψ θ ≤ thresholdExpectedReward V p ψ θ_star) :
    GameTheory.IsNashEquilibriumOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y)
      (thresholdProfile θ_star) :=
  isNashEquilibriumOn_of_isMaxOn_thresholdProfile
    (fun _ hx ↦ exists_thresholdProfile_mem_pi_ge_expectedReward h0V hV hp_nonneg hp_sum hψ hx)
    hmax

/-- Unconditional specialization of Corollary 2.1 to `(insert θ_bot V)^ι`, where `θ_bot < v`
for every `v ∈ V`: without assuming `0 ∈ V`, `V ⊆ [0, ∞)`, or `0 ≤ ψ`, any maximizer
`θ_star ∈ (insert θ_bot V)^ι` of `thresholdExpectedReward V p ψ` on `(insert θ_bot V)^ι`
induces a constrained pure Nash equilibrium on the full continuous box `strategyBox ι V`. -/
theorem isNashEquilibriumOn_of_isMaxOn_insert_below {V : Finset ℝ} {θ_bot : ℝ}
    {p : ι → ℝ → ℝ} {ψ : ℝ} {θ_star : ι → ℝ}
    (hbot : ∀ v ∈ V, θ_bot < v)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hmax : ∀ θ ∈ Set.pi Set.univ (fun _ : ι ↦ (insert θ_bot V : Set ℝ)),
      thresholdExpectedReward V p ψ θ ≤ thresholdExpectedReward V p ψ θ_star) :
    GameTheory.IsNashEquilibriumOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y)
      (thresholdProfile θ_star) :=
  isNashEquilibriumOn_of_isMaxOn_thresholdProfile
    (fun _ hx ↦ exists_thresholdProfile_mem_insert_ge_expectedReward hbot hp_nonneg hp_sum hx)
    hmax

/-- Counterexample showing that Problem (P3) restricted to $V^{\mathcal{N}}$ fails when
$0 \notin V$ (or more generally when $V$ lacks a threshold strictly below $\min V$): for
$V = \{1, 2\}$, $\psi = 0$, and $p_{m,1} = 9/10, p_{m,2} = 1/10$, every VoI value is strictly
positive and $p$ is a valid strictly positive PMF family, yet no threshold profile
$\boldsymbol{\theta} \in V^2$ is a constrained Nash equilibrium on `strategyBox (Fin 2) V`
(deviating unilaterally at node `0` to `thresholdStrategy 0` strictly increases expected reward
in all four grid cases). -/
theorem exists_cor21_counterexample_without_zero :
    ∃ (V : Finset ℝ) (p : Fin 2 → ℝ → ℝ),
      (0 : ℝ) ∉ V ∧
      (∀ v ∈ V, 0 < v) ∧
      (∀ m, ∀ v ∈ V, 0 < p m v) ∧
      (∀ m, ∑ v ∈ V, p m v = 1) ∧
      ∀ θ : Fin 2 → ℝ, (∀ i, θ i ∈ V) →
        ¬ GameTheory.IsNashEquilibriumOn (strategyBox (Fin 2) V)
            (fun _ y ↦ expectedReward V p 0 y) (thresholdProfile θ) := by
  let V : Finset ℝ := {1, 2}
  let p : Fin 2 → ℝ → ℝ :=
    fun _ v ↦ if v = 1 then (9 / 10 : ℝ) else if v = 2 then (1 / 10 : ℝ) else 0
  refine ⟨V, p, ?_, ?_, ?_, ?_, ?_⟩
  · simp [V]
  · intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> norm_num
  · intro _ v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> norm_num [p]
  · intro _
    rw [show V = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
    norm_num [p]
  · intro θ hθ hne
    have hdev :
        expectedReward V p 0 (Function.update (thresholdProfile θ) 0 (thresholdStrategy 0)) ≤
          expectedReward V p 0 (thresholdProfile θ) :=
      hne.le (thresholdStrategy_mem_strategyBox V 0 0)
    have hrew : ∀ y : Fin 2 → ℝ → ℝ,
        expectedReward V p 0 y =
          (1 * (1 - (9 / 10 * y 1 1 + 1 / 10 * y 1 2)) * (9 / 10) * y 0 1 +
           2 * (1 - (9 / 10 * y 1 1 + 1 / 10 * y 1 2)) * (1 / 10) * y 0 2) +
          (1 * (1 - (9 / 10 * y 0 1 + 1 / 10 * y 0 2)) * (9 / 10) * y 1 1 +
           2 * (1 - (9 / 10 * y 0 1 + 1 / 10 * y 0 2)) * (1 / 10) * y 1 2) := by
      intro y
      rw [expectedReward_def, zero_mul, sub_zero]
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      have hsumV : ∀ g : ℝ → ℝ, ∑ v ∈ V, g v = g 1 + g 2 := fun g ↦ by
        rw [show V = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
      rw [huniv2, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [otherSilenceProb_def, her0, her1, Finset.prod_singleton,
        expectedTxProb_def, hsumV]
      norm_num [p]
    rw [hrew, hrew] at hdev
    have h0 : θ 0 = 1 ∨ θ 0 = 2 := by simpa [V] using hθ 0
    have h1 : θ 1 = 1 ∨ θ 1 = 2 := by simpa [V] using hθ 1
    rcases h0 with h0_eq | h0_eq <;> rcases h1 with h1_eq | h1_eq
    all_goals
      simp only [thresholdProfile_def, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        h0_eq, h1_eq, thresholdStrategy_def] at hdev
      norm_num at hdev

end CorollaryThreshold

section ThresholdProfileBestResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expected transmission probability of a threshold strategy `thresholdStrategy θ` equals the
upper-tail probability $\sum_{w \in V,\, w > \theta} q(w)$. -/
theorem expectedTxProb_thresholdStrategy (V : Finset ℝ) (q : ℝ → ℝ) (θ : ℝ) :
    expectedTxProb V q (thresholdStrategy θ) = ∑ w ∈ V with θ < w, q w := by
  classical
  rw [expectedTxProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : θ < w
  · simp [hw]
  · simp [thresholdStrategy_of_le (not_lt.mp hw), hw]

/-- Expected transmitted VoI $\sum_{u \in V} u q(u) \mathbf{1}_{u > \theta}$ equals the restricted
sum $\sum_{u \in V,\, u > \theta} u q(u)$. -/
theorem sum_mul_thresholdStrategy (V : Finset ℝ) (q : ℝ → ℝ) (θ : ℝ) :
    ∑ u ∈ V, u * q u * thresholdStrategy θ u = ∑ u ∈ V with θ < u, u * q u := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : θ < u
  · simp [hu]
  · simp [thresholdStrategy_of_le (not_lt.mp hu), hu]

/-- Closed-form best-response threshold $\theta_n^*(\boldsymbol{\theta}_{-n})$ when all nodes
employ threshold strategies `θ : ι → ℝ`:
$$\theta_n^*(\boldsymbol{\theta}_{-n}) = \sum_{m \neq n} \frac{\sum_{u > \theta_m} u p_{m,u}}
{1 - \sum_{w > \theta_m} p_{m,w}} + \frac{\psi}{\zeta_n}.$$ -/
@[expose] noncomputable def thresholdBestResponse (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) : ℝ :=
  (∑ m ∈ Finset.univ.erase n,
    (∑ u ∈ V with θ m < u, u * p m u) / (1 - ∑ w ∈ V with θ m < w, p m w)) +
    ψ / otherSilenceProb V p (thresholdProfile θ) n

/-- Definitional equation for `thresholdBestResponse`. -/
theorem thresholdBestResponse_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) :
    thresholdBestResponse V p ψ θ n =
      (∑ m ∈ Finset.univ.erase n,
        (∑ u ∈ V with θ m < u, u * p m u) / (1 - ∑ w ∈ V with θ m < w, p m w)) +
        ψ / otherSilenceProb V p (thresholdProfile θ) n :=
  rfl

/-- Evaluating `bestResponseThreshold` at a threshold profile `thresholdProfile θ` yields
`thresholdBestResponse V p ψ θ n`. -/
theorem bestResponseThreshold_thresholdProfile_eq (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) :
    bestResponseThreshold V p ψ (thresholdProfile θ) n = thresholdBestResponse V p ψ θ n := by
  rw [bestResponseThreshold_def, thresholdBestResponse_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [thresholdProfile_def, sum_mul_thresholdStrategy, expectedTxProb_thresholdStrategy]

/-- When $\zeta_n(\boldsymbol{\theta}) > 0$ and `p n` is nonnegative on `V`,
`thresholdStrategy (thresholdBestResponse V p ψ θ n)` is a constrained best response for node `n`
against `thresholdProfile θ`. -/
theorem isBestResponseOn_thresholdStrategy_thresholdBestResponse {V : Finset ℝ}
    {p : ι → ℝ → ℝ} (ψ : ℝ) {θ : ι → ℝ} {n : ι}
    (hp : ∀ v ∈ V, 0 ≤ p n v) (hζ : 0 < otherSilenceProb V p (thresholdProfile θ) n) :
    GameTheory.IsBestResponseOn (strategyBox ι V) (fun _ y ↦ expectedReward V p ψ y) n
      (thresholdProfile θ) (thresholdStrategy (thresholdBestResponse V p ψ θ n)) := by
  rw [← bestResponseThreshold_thresholdProfile_eq]
  exact isBestResponseOn_thresholdStrategy_bestResponseThreshold ψ hp hζ

end ThresholdProfileBestResponse

end Papers.arxiv_2508_19141
