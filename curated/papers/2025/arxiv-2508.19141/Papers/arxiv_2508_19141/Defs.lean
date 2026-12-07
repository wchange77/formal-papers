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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): System Model & Core Definitions

Core definitions, strategy spaces, and expected-reward decompositions for the pull-based and
push-based Goal-Oriented Medium Access (GoMA) system model.

## Main declarations

- `pullReward`, `expectedPullReward`, `weightedTailExpectation`: pull-based reward
  $R^{\mathrm{pull}}(n) = \max\{0, V_n - \psi\}$ and its expectations.
- `strategyBox`: box constraint $[0, 1]^V$ for each node's value-dependent transmission
  probabilities.
- `expectedTxProb`, `otherSilenceProb`, `expectedReward`: average transmission probability
  $\bar{x}_n$, silence probability $\zeta_n = \prod_{\ell \neq n}(1 - \bar{x}_\ell)$ of other
  nodes, and expected push-based GoMA reward $\mathbb{E}[R \mid \mathbf{x}]$.
- `thresholdStrategy`, `thresholdProfile`, `thresholdExpectedReward`: deterministic threshold
  policies $x_{n,v} = \mathbf{1}_{v > \theta_n}$.
- `cdnsStrategy`: canonical Dominant Node Strategy (cDNS) in which a single node always
  transmits and all others remain silent.

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section II (`sec:system`),
  Equations (1)–(5) (`eq:rpull`, `eq:pull_action`, `eq:discrete_reward`), and Problem (P1)
  (`prob:discrete`).

## Formalization Notes

- Equation (2) (`eq:pull_action`) omits the $-\psi \Pr[V_n > \psi]$ transmission-cost term present
  in the expectation of Equation (1) (`eq:rpull`); `expectedPullReward` uses the exact
  expectation $\sum_{v \in V} p_{n,v} \max\{0, v - \psi\}$.
-/

public section

namespace Papers.arxiv_2508_19141

open scoped BigOperators

section PullModel

/-- Instantaneous pull-based reward $R^{\mathrm{pull}} = \max\{0, v - \psi\}$ when a polled node
with Value of Information `v` transmits only if `v > ψ` at transmission cost `ψ`. -/
@[expose] def pullReward (ψ v : ℝ) : ℝ :=
  max 0 (v - ψ)

/-- Definitional equation for `pullReward`. -/
theorem pullReward_def (ψ v : ℝ) :
    pullReward ψ v = max 0 (v - ψ) :=
  rfl

/-- Expected pull-based reward $\mathbb{E}[\max\{0, V_n - \psi\}]$ over finite value support `V`
with probability mass function `p`. -/
@[expose] def expectedPullReward (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  ∑ v ∈ V, p v * pullReward ψ v

/-- Definitional equation for `expectedPullReward`. -/
theorem expectedPullReward_def (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) :
    expectedPullReward V p ψ = ∑ v ∈ V, p v * pullReward ψ v :=
  rfl

/-- Rewrite `expectedPullReward` as a sum over values strictly exceeding `ψ`. -/
theorem expectedPullReward_eq_sum_filter (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) :
    expectedPullReward V p ψ = ∑ v ∈ V with ψ < v, p v * (v - ψ) := by
  classical
  rw [expectedPullReward_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ψ < v
  · simp [hv, pullReward_def, max_eq_right (sub_nonneg.mpr hv.le)]
  · simp [hv, pullReward_def, max_eq_left (sub_nonpos.mpr (not_lt.mp hv))]

/-- Weighted tail expectation $\mathbb{E}[V_n \mid V_n > \psi]\Pr[V_n > \psi] =
\sum_{v > \psi} v p_v$ appearing in the pull-based action rule. -/
@[expose] noncomputable def weightedTailExpectation (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  ∑ v ∈ V with ψ < v, v * p v

/-- Definitional equation for `weightedTailExpectation`. -/
theorem weightedTailExpectation_def (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) :
    weightedTailExpectation V p ψ = ∑ v ∈ V with ψ < v, v * p v :=
  rfl

/-- Exact relation between `expectedPullReward` and `weightedTailExpectation`:
$\mathbb{E}[\max\{0, V - \psi\}] = \sum_{v > \psi} v p_v - \psi \sum_{v > \psi} p_v$. -/
theorem expectedPullReward_eq_weightedTailExpectation_sub (V : Finset ℝ) (p : ℝ → ℝ) (ψ : ℝ) :
    expectedPullReward V p ψ =
      weightedTailExpectation V p ψ - ψ * ∑ v ∈ V with ψ < v, p v := by
  rw [expectedPullReward_eq_sum_filter, weightedTailExpectation_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Counterexample showing that maximizing `weightedTailExpectation` (Eq. (2)) can pick a node
with strictly lower `expectedPullReward` than the true optimal polled node when `ψ > 0`. -/
theorem exists_weightedTailExpectation_suboptimal_pull :
    ∃ (V : Finset ℝ) (p₀ p₁ : ℝ → ℝ) (ψ : ℝ),
      0 < ψ ∧
      (∀ v ∈ V, 0 ≤ p₀ v) ∧ ∑ v ∈ V, p₀ v = 1 ∧
      (∀ v ∈ V, 0 ≤ p₁ v) ∧ ∑ v ∈ V, p₁ v = 1 ∧
      weightedTailExpectation V p₁ ψ < weightedTailExpectation V p₀ ψ ∧
      expectedPullReward V p₀ ψ < expectedPullReward V p₁ ψ := by
  refine ⟨{0, 2, (7 / 2 : ℝ)},
    fun v ↦ if v = 2 then 1 else 0,
    fun v ↦ if v = (7 / 2 : ℝ) then (1 / 2 : ℝ) else if v = 0 then (1 / 2 : ℝ) else 0,
    1, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    dsimp only
    split_ifs <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · intro v _
    dsimp only
    split_ifs <;> norm_num
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · simp only [weightedTailExpectation_def, Finset.sum_filter]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  · simp only [expectedPullReward_def, pullReward_def]
    norm_num [Finset.sum_insert, Finset.sum_singleton]

end PullModel

section PushBasic

/-- Feasible strategy box $[0, 1]^V$ for each node in the discrete GoMA problem: functions
$f : \mathbb{R} \to \mathbb{R}$ taking values in $[0, 1]$ on `V`. -/
@[expose] def strategyBox (ι : Type*) (V : Finset ℝ) : ι → Set (ℝ → ℝ) :=
  fun _ ↦ {f : ℝ → ℝ | ∀ v ∈ V, 0 ≤ f v ∧ f v ≤ 1}

/-- Membership characterization for `strategyBox`. -/
@[simp, grind =]
theorem mem_strategyBox_iff {ι : Type*} {V : Finset ℝ} {i : ι} {f : ℝ → ℝ} :
    f ∈ strategyBox ι V i ↔ ∀ v ∈ V, 0 ≤ f v ∧ f v ≤ 1 :=
  Iff.rfl

/-- Expected transmission probability $\bar{x}_n = \sum_{v \in V} p_v f(v)$ of a node with PMF
`p` playing strategy `f`. -/
@[expose] def expectedTxProb (V : Finset ℝ) (p : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ v ∈ V, p v * f v

/-- Definitional equation for `expectedTxProb`. -/
theorem expectedTxProb_def (V : Finset ℝ) (p : ℝ → ℝ) (f : ℝ → ℝ) :
    expectedTxProb V p f = ∑ v ∈ V, p v * f v :=
  rfl

/-- Nonnegativity of `expectedTxProb` for strategies in `strategyBox`. -/
theorem expectedTxProb_nonneg {V : Finset ℝ} {p : ℝ → ℝ} {f : ℝ → ℝ}
    (hp : ∀ v ∈ V, 0 ≤ p v) (hf : ∀ v ∈ V, 0 ≤ f v ∧ f v ≤ 1) :
    0 ≤ expectedTxProb V p f := by
  rw [expectedTxProb_def]
  exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hp v hv) (hf v hv).1

/-- Upper bound `expectedTxProb ≤ 1` when `p` sums to `1` on `V` and `f ∈ [0, 1]`. -/
theorem expectedTxProb_le_one {V : Finset ℝ} {p : ℝ → ℝ} {f : ℝ → ℝ}
    (hp_nonneg : ∀ v ∈ V, 0 ≤ p v) (hp_sum : ∑ v ∈ V, p v = 1)
    (hf : ∀ v ∈ V, 0 ≤ f v ∧ f v ≤ 1) :
    expectedTxProb V p f ≤ 1 := by
  rw [expectedTxProb_def, ← hp_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  calc
    p v * f v ≤ p v * 1 := mul_le_mul_of_nonneg_left (hf v hv).2 (hp_nonneg v hv)
    _ = p v := mul_one (p v)

/-- Deterministic threshold strategy $x_{n,v} = \mathbf{1}_{v > \theta}$: transmits with
probability `1` when `θ < v` and `0` when `v ≤ θ`. -/
@[expose] noncomputable def thresholdStrategy (θ : ℝ) (v : ℝ) : ℝ :=
  if θ < v then 1 else 0

/-- Definitional equation for `thresholdStrategy`. -/
theorem thresholdStrategy_def (θ v : ℝ) :
    thresholdStrategy θ v = if θ < v then 1 else 0 :=
  rfl

/-- Evaluation of `thresholdStrategy` when `v ≤ θ`. -/
@[simp]
theorem thresholdStrategy_of_le {θ v : ℝ} (hv : v ≤ θ) :
    thresholdStrategy θ v = 0 := by
  simp [thresholdStrategy_def, not_lt.mpr hv]

/-- Evaluation of `thresholdStrategy` when `θ < v`. -/
@[simp]
theorem thresholdStrategy_of_lt {θ v : ℝ} (hv : θ < v) :
    thresholdStrategy θ v = 1 := by
  simp [thresholdStrategy_def, hv]

/-- Every `thresholdStrategy` lies in `strategyBox`. -/
theorem thresholdStrategy_mem_strategyBox {ι : Type*} (V : Finset ℝ) (i : ι) (θ : ℝ) :
    thresholdStrategy θ ∈ strategyBox ι V i := by
  intro v _
  by_cases hv : θ < v
  · simp [hv]
  · simp [thresholdStrategy_def, hv]

/-- Joint threshold strategy profile induced by threshold vector `θ : ι → ℝ`. -/
@[expose] noncomputable def thresholdProfile {ι : Type*} (θ : ι → ℝ) : ι → ℝ → ℝ :=
  fun n ↦ thresholdStrategy (θ n)

/-- Definitional equation for `thresholdProfile`. -/
theorem thresholdProfile_def {ι : Type*} (θ : ι → ℝ) :
    thresholdProfile θ = fun n ↦ thresholdStrategy (θ n) :=
  rfl

/-- Canonical Dominant Node Strategy (cDNS) in which node `k` always transmits (`1`) and every
other node `n ≠ k` always remains silent (`0`). -/
@[expose] def cdnsStrategy {ι : Type*} [DecidableEq ι] (k : ι) : ι → ℝ → ℝ :=
  fun n _ ↦ if n = k then 1 else 0

/-- Definitional equation for `cdnsStrategy`. -/
theorem cdnsStrategy_def {ι : Type*} [DecidableEq ι] (k : ι) (n : ι) (v : ℝ) :
    cdnsStrategy k n v = if n = k then 1 else 0 :=
  rfl

/-- Evaluation of `cdnsStrategy` at the dominant node `k`. -/
@[simp]
theorem cdnsStrategy_self {ι : Type*} [DecidableEq ι] (k : ι) (v : ℝ) :
    cdnsStrategy k k v = 1 := by
  simp [cdnsStrategy_def]

/-- Evaluation of `cdnsStrategy` at a non-dominant node `n ≠ k`. -/
@[simp]
theorem cdnsStrategy_of_ne {ι : Type*} [DecidableEq ι] {k n : ι} (hnk : n ≠ k) (v : ℝ) :
    cdnsStrategy k n v = 0 := by
  simp [cdnsStrategy_def, hnk]

/-- Every `cdnsStrategy` belongs to the feasible strategy box. -/
theorem cdnsStrategy_mem_strategyBox {ι : Type*} [DecidableEq ι]
    (V : Finset ℝ) (k i : ι) :
    cdnsStrategy k i ∈ strategyBox ι V i := by
  intro v _
  by_cases hik : i = k
  · simp [hik]
  · simp [hik]

end PushBasic

section PushNetwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Silence probability $\zeta_n = \prod_{\ell \neq n} (1 - \bar{x}_\ell)$ that all nodes other
than `n` remain silent under strategy profile `x`. -/
@[expose] def otherSilenceProb (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ) (n : ι) : ℝ :=
  ∏ l ∈ Finset.univ.erase n, (1 - expectedTxProb V (p l) (x l))

/-- Definitional equation for `otherSilenceProb`. -/
theorem otherSilenceProb_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (x : ι → ℝ → ℝ) (n : ι) :
    otherSilenceProb V p x n =
      ∏ l ∈ Finset.univ.erase n, (1 - expectedTxProb V (p l) (x l)) :=
  rfl

/-- Updating node `n`'s own strategy does not change `otherSilenceProb V p x n`. -/
@[simp]
theorem otherSilenceProb_update_self (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (f : ℝ → ℝ) :
    otherSilenceProb V p (Function.update x n f) n = otherSilenceProb V p x n := by
  rw [otherSilenceProb_def, otherSilenceProb_def]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hln : l ≠ n := Finset.ne_of_mem_erase hl
  rw [Function.update_of_ne hln]

/-- Factoring out `1 - x̄_n` from `otherSilenceProb` at another node `m ≠ n`. -/
theorem otherSilenceProb_eq_mul_of_ne (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (x : ι → ℝ → ℝ) {m n : ι} (hmn : m ≠ n) :
    otherSilenceProb V p x m =
      (1 - expectedTxProb V (p n) (x n)) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) := by
  rw [otherSilenceProb_def]
  have hn_mem : n ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩
  exact (Finset.mul_prod_erase (Finset.univ.erase m) _ hn_mem).symm

/-- Updating node `n`'s strategy scales `otherSilenceProb` at `m ≠ n` linearly in `1 - x̄_n`. -/
theorem otherSilenceProb_update_of_ne (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (x : ι → ℝ → ℝ) {m n : ι} (hmn : m ≠ n) (f : ℝ → ℝ) :
    otherSilenceProb V p (Function.update x n f) m =
      (1 - expectedTxProb V (p n) f) *
        ∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l)) := by
  rw [otherSilenceProb_eq_mul_of_ne V p (Function.update x n f) hmn, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hln : l ≠ n := (Finset.mem_erase.mp hl).1
  rw [Function.update_of_ne hln]

/-- Nonnegativity of `otherSilenceProb` when each node's transmission probability lies in
`[0, 1]`. -/
theorem otherSilenceProb_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} {x : ι → ℝ → ℝ}
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hx : ∀ l, ∀ v ∈ V, 0 ≤ x l v ∧ x l v ≤ 1) (n : ι) :
    0 ≤ otherSilenceProb V p x n := by
  rw [otherSilenceProb_def]
  refine Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr ?_
  exact expectedTxProb_le_one (hp_nonneg l) (hp_sum l) (hx l)

/-- Upper bound `otherSilenceProb ≤ 1` when each node's transmission probability lies in
`[0, 1]`. -/
theorem otherSilenceProb_le_one {V : Finset ℝ} {p : ι → ℝ → ℝ} {x : ι → ℝ → ℝ}
    (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v) (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1)
    (hx : ∀ l, ∀ v ∈ V, 0 ≤ x l v ∧ x l v ≤ 1) (n : ι) :
    otherSilenceProb V p x n ≤ 1 := by
  rw [otherSilenceProb_def]
  have h0 : ∀ l, 0 ≤ 1 - expectedTxProb V (p l) (x l) := fun l ↦
    sub_nonneg.mpr (expectedTxProb_le_one (hp_nonneg l) (hp_sum l) (hx l))
  have h1 : ∀ l, 1 - expectedTxProb V (p l) (x l) ≤ 1 := fun l ↦
    sub_le_self _ (expectedTxProb_nonneg (hp_nonneg l) (hx l))
  induction Finset.univ.erase n using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ l ∈ s, (1 - expectedTxProb V (p l) (x l)) :=
      Finset.prod_nonneg fun l _ ↦ h0 l
    calc
      (1 - expectedTxProb V (p a) (x a)) * ∏ l ∈ s, (1 - expectedTxProb V (p l) (x l))
        ≤ 1 * ∏ l ∈ s, (1 - expectedTxProb V (p l) (x l)) :=
          mul_le_mul_of_nonneg_right (h1 a) hprod_nonneg
      _ = ∏ l ∈ s, (1 - expectedTxProb V (p l) (x l)) := one_mul _
      _ ≤ 1 := ih

/-- Expected push-based GoMA reward
$\mathbb{E}[R \mid \mathbf{x}] = \sum_{n \in \mathcal{N}} \sum_{v \in V}
v \zeta_n p_{n,v} x_{n,v} - \psi \sum_{n \in \mathcal{N}} \bar{x}_n$. -/
@[expose] def expectedReward (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) (x : ι → ℝ → ℝ) : ℝ :=
  ∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v -
    ψ * ∑ n : ι, expectedTxProb V (p n) (x n)

/-- Definitional equation for `expectedReward`. -/
theorem expectedReward_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) (x : ι → ℝ → ℝ) :
    expectedReward V p ψ x =
      ∑ n : ι, ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * x n v -
        ψ * ∑ n : ι, expectedTxProb V (p n) (x n) :=
  rfl

/-- Affine decomposition of `expectedReward V p ψ (Function.update x n f)` with respect to node
`n`'s strategy `f`: separates terms independent of `f` from a linear functional of `f`. -/
theorem expectedReward_update_eq (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (x : ι → ℝ → ℝ) (n : ι) (f : ℝ → ℝ) :
    expectedReward V p ψ (Function.update x n f) =
      (∑ m ∈ Finset.univ.erase n,
          (∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
              (1 - expectedTxProb V (p l) (x l))) * p m u * x m u) -
        ψ * ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m)) +
      ∑ v ∈ V,
        (v * otherSilenceProb V p x n -
          ∑ m ∈ Finset.univ.erase n,
            (∑ u ∈ V, u * (∏ l ∈ (Finset.univ.erase m).erase n,
                (1 - expectedTxProb V (p l) (x l))) * p m u * x m u) -
          ψ) * p n v * f v := by
  rw [expectedReward_def]
  have hsum_n : ∀ g : ι → ℝ, ∑ m : ι, g m = g n + ∑ m ∈ Finset.univ.erase n, g m :=
    fun g ↦ (Finset.add_sum_erase Finset.univ g (Finset.mem_univ n)).symm
  rw [hsum_n (fun m ↦ ∑ v ∈ V, v * otherSilenceProb V p (Function.update x n f) m *
        p m v * Function.update x n f m v),
      hsum_n (fun m ↦ expectedTxProb V (p m) (Function.update x n f m))]
  simp only [Function.update_self, otherSilenceProb_update_self]
  let A : ℝ := ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
    u * (∏ l ∈ (Finset.univ.erase m).erase n, (1 - expectedTxProb V (p l) (x l))) *
      p m u * x m u
  have h_other_sum :
      ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          u * otherSilenceProb V p (Function.update x n f) m * p m u *
            Function.update x n f m u =
        A - expectedTxProb V (p n) f * A := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    rw [otherSilenceProb_update_of_ne V p x hmn f, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Function.update_of_ne hmn]
    ring
  have h_tx_other :
      ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (Function.update x n f m) =
        ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [h_other_sum, h_tx_other]
  have h_lin :
      ∑ v ∈ V, v * otherSilenceProb V p x n * p n v * f v -
        expectedTxProb V (p n) f * A - ψ * expectedTxProb V (p n) f =
      ∑ v ∈ V, (v * otherSilenceProb V p x n - A - ψ) * p n v * f v := by
    rw [expectedTxProb_def, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  calc
    (∑ v ∈ V, v * otherSilenceProb V p x n * p n v * f v +
        (A - expectedTxProb V (p n) f * A)) -
      ψ * (expectedTxProb V (p n) f +
        ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m))
      = (A - ψ * ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m)) +
          (∑ v ∈ V, v * otherSilenceProb V p x n * p n v * f v -
            expectedTxProb V (p n) f * A - ψ * expectedTxProb V (p n) f) := by ring
    _ = (A - ψ * ∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (x m)) +
          ∑ v ∈ V, (v * otherSilenceProb V p x n - A - ψ) * p n v * f v := by rw [h_lin]

/-- Expected push-based GoMA reward under threshold profile `θ`. -/
@[expose] noncomputable def thresholdExpectedReward (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) : ℝ :=
  expectedReward V p ψ (thresholdProfile θ)

/-- Definitional equation for `thresholdExpectedReward`. -/
theorem thresholdExpectedReward_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ) (θ : ι → ℝ) :
    thresholdExpectedReward V p ψ θ = expectedReward V p ψ (thresholdProfile θ) :=
  rfl

/-- Toy example (Section II-C): in a symmetric binary anomaly network (`V = {0, 1}`, anomaly
probability `p`) with zero cost (`ψ = 0`), a symmetric push-based strategy transmitting on
anomalies (`x_{n,1} = q`, `x_{n,0} = 0`) achieves expected reward `N * p * q * (1 - p * q)^(N - 1)`,
which strictly exceeds the cDNS reward `p` whenever `p < 1 / N` and `q = 1`. -/
theorem toyBinary_symmetric_push_reward {N : ℕ} (p ψ q : ℝ) :
    let V : Finset ℝ := {0, 1}
    let pmf : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then p else if v = 0 then 1 - p else 0
    let x : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then q else 0
    expectedReward V pmf ψ x =
      (N : ℝ) * p * q * ((1 - p * q) ^ (N - 1) - ψ) := by
  intro V pmf x
  have htx : ∀ n : Fin N, expectedTxProb V (pmf n) (x n) = p * q := by
    intro n
    simp [V, pmf, x, expectedTxProb_def]
  have hsil : ∀ n : Fin N, otherSilenceProb V pmf x n = (1 - p * q) ^ (N - 1) := by
    intro n
    simp [otherSilenceProb_def, htx, Finset.prod_const, Finset.card_erase_of_mem]
  simp only [expectedReward_def, htx, hsil, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hv : ∀ n : Fin N,
      ∑ v ∈ V, v * (1 - p * q) ^ (N - 1) * pmf n v * x n v =
        (1 - p * q) ^ (N - 1) * p * q := by
    intro n
    simp [V, pmf, x]
  simp only [hv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- In the binary anomaly network (`V = {0, 1}`), the canonical Dominant Node Strategy
`cdnsStrategy k` achieves expected reward `p - ψ`. -/
theorem toyBinary_cdns_reward {N : ℕ} (k : Fin N) (p ψ : ℝ) :
    let V : Finset ℝ := {0, 1}
    let pmf : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then p else if v = 0 then 1 - p else 0
    expectedReward V pmf ψ (cdnsStrategy k) = p - ψ := by
  intro V pmf
  have htx_k : expectedTxProb V (pmf k) (cdnsStrategy k k) = 1 := by
    simp [V, pmf, expectedTxProb_def]
  have htx_ne : ∀ n : Fin N, n ≠ k → expectedTxProb V (pmf n) (cdnsStrategy k n) = 0 := by
    intro n hnk
    simp [V, pmf, expectedTxProb_def, hnk]
  have hsil_k : otherSilenceProb V pmf (cdnsStrategy k) k = 1 := by
    rw [otherSilenceProb_def]
    refine Finset.prod_eq_one fun l hl ↦ ?_
    rw [htx_ne l (Finset.ne_of_mem_erase hl), sub_zero]
  have hsum_val :
      ∑ n : Fin N, ∑ v ∈ V, v * otherSilenceProb V pmf (cdnsStrategy k) n *
        pmf n v * cdnsStrategy k n v = p := by
    rw [Finset.sum_eq_single k]
    · simp [V, pmf, hsil_k]
    · intro n _ hnk
      simp [V, hnk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hsum_tx : ∑ n : Fin N, expectedTxProb V (pmf n) (cdnsStrategy k n) = 1 := by
    rw [Finset.sum_eq_single k (fun n _ hnk ↦ htx_ne n hnk)
      (fun hk ↦ (hk (Finset.mem_univ k)).elim), htx_k]
  rw [expectedReward_def, hsum_val, hsum_tx, mul_one]

/-- In the binary anomaly network (`V = {0, 1}`), polling a single dominant node `k` that
transmits only upon observing an anomaly (`v = 1`) achieves expected reward `p * (1 - ψ)`. -/
theorem toyBinary_singleNodeAnomaly_reward {N : ℕ} (k : Fin N) (p ψ : ℝ) :
    let V : Finset ℝ := {0, 1}
    let pmf : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then p else if v = 0 then 1 - p else 0
    let x_dom : Fin N → ℝ → ℝ := fun n v ↦ if n = k ∧ v = 1 then 1 else 0
    expectedReward V pmf ψ x_dom = p * (1 - ψ) := by
  intro V pmf x_dom
  have htx_ne : ∀ n : Fin N, n ≠ k → expectedTxProb V (pmf n) (x_dom n) = 0 := by
    intro n hnk
    simp [V, pmf, x_dom, expectedTxProb_def, hnk]
  have htx_k : expectedTxProb V (pmf k) (x_dom k) = p := by
    simp [V, pmf, x_dom, expectedTxProb_def]
  have hsil_k : otherSilenceProb V pmf x_dom k = 1 := by
    rw [otherSilenceProb_def]
    refine Finset.prod_eq_one fun l hl ↦ ?_
    rw [htx_ne l (Finset.ne_of_mem_erase hl), sub_zero]
  have hsum_val :
      ∑ n : Fin N, ∑ v ∈ V, v * otherSilenceProb V pmf x_dom n * pmf n v * x_dom n v = p := by
    rw [Finset.sum_eq_single k]
    · simp [V, pmf, x_dom, hsil_k]
    · intro n _ hnk
      simp [V, x_dom, hnk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hsum_tx : ∑ n : Fin N, expectedTxProb V (pmf n) (x_dom n) = p := by
    rw [Finset.sum_eq_single k (fun n _ hnk ↦ htx_ne n hnk)
      (fun hk ↦ (hk (Finset.mem_univ k)).elim), htx_k]
  rw [expectedReward_def, hsum_val, hsum_tx]
  ring

/-- In the `N`-node binary symmetric network (`2 ≤ N`) with `0 < p < 1 / N` and `ψ = 0`,
symmetric anomaly push (`q = 1`) strictly outperforms `cdnsStrategy k` in `expectedReward`. -/
theorem toyBinary_push_gt_cdns {N : ℕ} (hN : 2 ≤ N) (k : Fin N) {p : ℝ}
    (hp0 : 0 < p) (hpN : p < 1 / (N : ℝ)) :
    let V : Finset ℝ := {0, 1}
    let pmf : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then p else if v = 0 then 1 - p else 0
    let x_push : Fin N → ℝ → ℝ := fun _ v ↦ if v = 1 then 1 else 0
    expectedReward V pmf 0 (cdnsStrategy k) < expectedReward V pmf 0 x_push := by
  intro V pmf x_push
  rw [toyBinary_cdns_reward k p 0, toyBinary_symmetric_push_reward p 0 1]
  simp only [sub_zero, mul_one]
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1N : 1 / (N : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
  have hbern : 1 - ((N - 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (N - 1) := by
    have h := one_add_mul_le_pow (a := -p) (by linarith) (N - 1)
    simpa [sub_eq_add_neg] using h
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hbern
  have hgt_inv : (1 : ℝ) / (N : ℝ) < (1 - p) ^ (N - 1) := by
    have hmul : ((N : ℝ) - 1) * p < ((N : ℝ) - 1) * (1 / (N : ℝ)) :=
      mul_lt_mul_of_pos_left hpN (by linarith)
    have hident : 1 - ((N : ℝ) - 1) * (1 / (N : ℝ)) = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  have hmul_lt := mul_lt_mul_of_pos_left hgt_inv (mul_pos hN_pos hp0)
  have hcancel : (N : ℝ) * p * (1 / (N : ℝ)) = p := by
    field_simp [hN_pos.ne']
  linarith

/-- In the 2-node binary symmetric network with `0 < p < 1/2` and `ψ = 0`, symmetric push-based
access (`q = 1`) strictly outperforms `cdnsStrategy k` in `expectedReward`. -/
theorem toyBinary_two_node_push_gt_cdns (k : Fin 2) {p : ℝ}
    (hp0 : 0 < p) (hphalf : p < 1 / 2) :
    let V : Finset ℝ := {0, 1}
    let pmf : Fin 2 → ℝ → ℝ := fun _ v ↦ if v = 1 then p else if v = 0 then 1 - p else 0
    let x_push : Fin 2 → ℝ → ℝ := fun _ v ↦ if v = 1 then 1 else 0
    expectedReward V pmf 0 (cdnsStrategy k) < expectedReward V pmf 0 x_push := by
  exact toyBinary_push_gt_cdns (by norm_num) k hp0 (by norm_num at hphalf ⊢; exact hphalf)

end PushNetwork

end Papers.arxiv_2508_19141
