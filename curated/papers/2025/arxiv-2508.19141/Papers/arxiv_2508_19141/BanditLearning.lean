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
public import Papers.arxiv_2508_19141.BestResponse
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goal-Oriented Medium Access (GoMA): Distributed $\varepsilon$-Hedge Semi-Bandit Learning

Formalization of the distributed $\varepsilon$-Hedge learning dynamics, counterfactual
semi-bandit feedback estimator (Algorithm 2), and unbiasedness and finite-variance guarantees
(Theorem 4) for push-based Goal-Oriented Medium Access (GoMA), proven under standard Lean axioms.

## Main declarations

- `epsHedgeProb`, `epsHedgeProb_nonneg`, `sum_epsHedgeProb`, `epsHedgeProb_pos_of_mem`,
  `isSimplexWeightOn_epsHedgeProb`: exploration-mixed Gibbs-Boltzmann action distribution
  for $\varepsilon$-Hedge over finite threshold support `V`.
- `epsHedgeUpdate`, `epsHedgeIterate`, `robbinsMonroStep`, `robbinsMonroStep_pos`,
  `robbinsMonroStep_antitone`: cumulative reward-estimate recursion (Equation 20) and
  Robbins-Monro step-size sequence $\gamma_i = c (i + 1)^{-\kappa}$.
- `SlotOutcome`, `semiBanditEstimate`: counterfactual semi-bandit reward estimator
  $\hat{r}_n^{(i)}(\theta)$ from Algorithm 2 (`alg:semibandit`).
- `nodeTxProb`, `aggTxRate`, `otherAnyTxProb`, `otherSingleSuccessProb`,
  `otherSingleSuccessVoI`, `otherCondVoI`: stationary network-level traffic and Value of
  Information statistics $\rho_m, \bar{\rho}, \alpha_n, \beta_n, \mu_{-n}, \lambda_n$.
- `condExpectedSemiBanditEstimate`, `condExpectedSemiBanditEstimate_eq`,
  `expectedSemiBanditEstimate`, `expected_semiBanditEstimate_eq_thresholdExpectedReward`:
  conditional and unconditional unbiasedness of Algorithm 2 (Theorem 4, part 1).
- `semiBanditEstimateSecondMoment`, `semiBanditEstimateVariance`,
  `semiBanditEstimateVariance_nonneg`, `semiBanditEstimateVariance_le`: second moment,
  nonnegativity, and explicit finite upper bound on the estimator variance (Theorem 4, part 2).
- `proseSemiBanditEstimate`, `condExpectedProseSemiBanditEstimate_sub_eq`,
  `prose_nc_bias_of_silent`, `exists_prose_nc_bias_mismatch`: exact bias quantification and
  3-node counterexample for the Section V prose collision-count formula.

## Source correspondence

- `paper.tex` (`arXiv:2508.19141v1`), Section V (`sec:bandit`),
  Equations (19)-(20), Algorithm 2 (`alg:semibandit`), and Theorem 4 (`th:bandit`).

## Formalization Notes

- In Section V (`paper.tex:591`), the prose proof defines the expected number of other
  colliding transmitters when node $n$ is silent as
  $N_c = (\bar{\rho}(i) - \rho_n(i) - \beta_n(i))\alpha_n(i)^{-1}$ instead of dividing by
  $\alpha_n(i) - \beta_n(i)$ as in Algorithm 2 (line 546). `prose_nc_bias_of_silent` and
  `exists_prose_nc_bias_mismatch` prove that dividing by $\alpha_n(i)$ introduces a strict
  positive bias whenever $\psi > 0$, $\beta_n > 0$, and $\alpha_n - \beta_n > 0$.
-/

public section

namespace Papers.arxiv_2508_19141

open scoped BigOperators

section EpsHedge

/-- Action-selection probability of the $\varepsilon$-Hedge algorithm over finite threshold
support `V`: mixes uniform exploration with weight `ε` and Gibbs-Boltzmann (`Finset.softmax`)
exploitation with weight `1 - ε`. -/
noncomputable def epsHedgeProb (V : Finset ℝ) (ε : ℝ) (rBar : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ∈ V then ε * (V.card : ℝ)⁻¹ + (1 - ε) * V.softmax rBar θ else 0

/-- Definitional equation for `epsHedgeProb`. -/
theorem epsHedgeProb_def (V : Finset ℝ) (ε : ℝ) (rBar : ℝ → ℝ) (θ : ℝ) :
    epsHedgeProb V ε rBar θ =
      if θ ∈ V then ε * (V.card : ℝ)⁻¹ + (1 - ε) * V.softmax rBar θ else 0 := by
  unfold epsHedgeProb; rfl

/-- Evaluation of `epsHedgeProb` on a threshold `θ ∈ V`. -/
@[simp]
theorem epsHedgeProb_of_mem {V : Finset ℝ} (ε : ℝ) (rBar : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ V) :
    epsHedgeProb V ε rBar θ = ε * (V.card : ℝ)⁻¹ + (1 - ε) * V.softmax rBar θ := by
  rw [epsHedgeProb_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- Evaluation of `epsHedgeProb` outside `V`. -/
@[simp]
theorem epsHedgeProb_of_notMem {V : Finset ℝ} (ε : ℝ) (rBar : ℝ → ℝ) {θ : ℝ} (hθ : θ ∉ V) :
    epsHedgeProb V ε rBar θ = 0 := by
  rw [epsHedgeProb_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hθ

/-- Nonnegativity of `epsHedgeProb` for any exploration rate `ε ∈ [0, 1]`. -/
theorem epsHedgeProb_nonneg {V : Finset ℝ} {ε : ℝ} (rBar : ℝ → ℝ) (θ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ epsHedgeProb V ε rBar θ := by
  by_cases hθ : θ ∈ V
  · rw [epsHedgeProb_of_mem ε rBar hθ]
    exact add_nonneg
      (mul_nonneg hε0 (inv_nonneg.mpr (Nat.cast_nonneg V.card)))
      (mul_nonneg (sub_nonneg.mpr hε1) (V.softmax_nonneg rBar θ))
  · rw [epsHedgeProb_of_notMem ε rBar hθ]

/-- Normalization of `epsHedgeProb` on any nonempty finite threshold set `V`. -/
theorem sum_epsHedgeProb {V : Finset ℝ} (hV : V.Nonempty) (ε : ℝ) (rBar : ℝ → ℝ) :
    ∑ θ ∈ V, epsHedgeProb V ε rBar θ = 1 := by
  have hcard_ne : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_pos.ne'
  calc
    ∑ θ ∈ V, epsHedgeProb V ε rBar θ
      = ∑ θ ∈ V, (ε * (V.card : ℝ)⁻¹ + (1 - ε) * V.softmax rBar θ) :=
          Finset.sum_congr rfl fun θ hθ ↦ epsHedgeProb_of_mem ε rBar hθ
    _ = (V.card : ℝ) * (ε * (V.card : ℝ)⁻¹) + (1 - ε) * ∑ θ ∈ V, V.softmax rBar θ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ = ε + (1 - ε) := by
          rw [Finset.sum_softmax hV rBar, mul_left_comm, mul_inv_cancel₀ hcard_ne, mul_one, mul_one]
    _ = 1 := by ring

/-- Strict positivity of `epsHedgeProb` at every `θ ∈ V` when `0 < ε` and `ε ≤ 1`. -/
theorem epsHedgeProb_pos_of_mem {V : Finset ℝ} {ε : ℝ} (rBar : ℝ → ℝ) {θ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hθ : θ ∈ V) :
    0 < epsHedgeProb V ε rBar θ := by
  have hV : V.Nonempty := ⟨θ, hθ⟩
  rw [epsHedgeProb_of_mem ε rBar hθ]
  exact add_pos_of_pos_of_nonneg
    (mul_pos hε0 (inv_pos.mpr (Nat.cast_pos.mpr hV.card_pos)))
    (mul_nonneg (sub_nonneg.mpr hε1) (V.softmax_nonneg rBar θ))

/-- On any nonempty finite set `V`, `epsHedgeProb V ε rBar` defines a probability simplex weight
whenever `0 ≤ ε` and `ε ≤ 1`. -/
theorem isSimplexWeightOn_epsHedgeProb {V : Finset ℝ} (hV : V.Nonempty) {ε : ℝ}
    (rBar : ℝ → ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    V.IsSimplexWeightOn (epsHedgeProb V ε rBar) :=
  Finset.isSimplexWeightOn_iff.mpr
    ⟨fun θ _ ↦ epsHedgeProb_nonneg rBar θ hε0 hε1, sum_epsHedgeProb hV ε rBar⟩

/-- Single-step cumulative reward update $\bar{r}^{(i)}(\theta) = \bar{r}^{(i-1)}(\theta) +
\gamma_i \hat{r}^{(i)}(\theta)$ from Equation (20). -/
def epsHedgeUpdate (rBar rHat : ℝ → ℝ) (γ : ℝ) (θ : ℝ) : ℝ :=
  rBar θ + γ * rHat θ

/-- Definitional equation for `epsHedgeUpdate`. -/
theorem epsHedgeUpdate_def (rBar rHat : ℝ → ℝ) (γ : ℝ) :
    epsHedgeUpdate rBar rHat γ = fun θ ↦ rBar θ + γ * rHat θ := by
  unfold epsHedgeUpdate; rfl

/-- Pointwise evaluation of `epsHedgeUpdate`. -/
@[simp]
theorem epsHedgeUpdate_apply (rBar rHat : ℝ → ℝ) (γ θ : ℝ) :
    epsHedgeUpdate rBar rHat γ θ = rBar θ + γ * rHat θ := by
  unfold epsHedgeUpdate; rfl

/-- Multi-step $\varepsilon$-Hedge cumulative reward recursion starting from `r0`. -/
def epsHedgeIterate (r0 : ℝ → ℝ) (rHatSeq : ℕ → ℝ → ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  Nat.rec r0 (fun m ih ↦ epsHedgeUpdate ih (rHatSeq (m + 1)) (γ (m + 1))) k

/-- Base step of `epsHedgeIterate`. -/
@[simp]
theorem epsHedgeIterate_zero (r0 : ℝ → ℝ) (rHatSeq : ℕ → ℝ → ℝ) (γ : ℕ → ℝ) :
    epsHedgeIterate r0 rHatSeq γ 0 = r0 := by
  unfold epsHedgeIterate; rfl

/-- Inductive step of `epsHedgeIterate`. -/
@[simp]
theorem epsHedgeIterate_succ (r0 : ℝ → ℝ) (rHatSeq : ℕ → ℝ → ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    epsHedgeIterate r0 rHatSeq γ (k + 1) =
      epsHedgeUpdate (epsHedgeIterate r0 rHatSeq γ k) (rHatSeq (k + 1)) (γ (k + 1)) := by
  unfold epsHedgeIterate; rfl

/-- Robbins-Monro step-size sequence $\gamma_i = c (i + 1)^{-\kappa}$ indexed from `i = 0`. -/
noncomputable def robbinsMonroStep (c κ : ℝ) (i : ℕ) : ℝ :=
  c * ((i + 1 : ℝ)) ^ (-κ)

/-- Definitional equation for `robbinsMonroStep`. -/
theorem robbinsMonroStep_def (c κ : ℝ) (i : ℕ) :
    robbinsMonroStep c κ i = c * ((i + 1 : ℝ)) ^ (-κ) := by
  unfold robbinsMonroStep; rfl

/-- Positivity of `robbinsMonroStep` whenever `0 < c`. -/
theorem robbinsMonroStep_pos {c : ℝ} (hc : 0 < c) (κ : ℝ) (i : ℕ) :
    0 < robbinsMonroStep c κ i := by
  rw [robbinsMonroStep_def]
  exact mul_pos hc (Real.rpow_pos_of_pos (by positivity) (-κ))

/-- Antitonicity (nonincreasing decay) of `robbinsMonroStep` for `0 ≤ c` and `0 ≤ κ`. -/
theorem robbinsMonroStep_antitone {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    Antitone (robbinsMonroStep c κ) := by
  intro i j hij
  rw [robbinsMonroStep_def, robbinsMonroStep_def]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hle : (i + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hκ)

end EpsHedge

section SemiBanditEstimator

/-- Channel feedback outcome broadcast by the receiver after each slot. -/
inductive SlotOutcome
  | silence
  | success
  | collision
  deriving DecidableEq, Repr

/-- Counterfactual semi-bandit reward estimator $\hat{r}_n^{(i)}(\theta)$ from Algorithm 2
(`alg:semibandit`). -/
noncomputable def semiBanditEstimate (ψ θ_cur : ℝ) (ω : SlotOutcome)
    (v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) : ℝ :=
  let a := thresholdStrategy θ v_n
  match ω with
  | SlotOutcome.silence => a * (v_n - ψ)
  | SlotOutcome.success =>
    if θ_cur < v_n then a * (v_n - ψ) else (1 - a) * v_rx - (1 + a) * ψ
  | SlotOutcome.collision =>
    if θ_cur < v_n then
      (1 - a) * lam_n - ψ * (ρBar - ρ_n) / α_n - ψ * a
    else
      -(ψ * (ρBar - ρ_n - β_n) / (α_n - β_n)) - ψ * a

/-- Definitional equation for `semiBanditEstimate`. -/
theorem semiBanditEstimate_def (ψ θ_cur : ℝ) (ω : SlotOutcome)
    (v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) :
    semiBanditEstimate ψ θ_cur ω v_n v_rx ρBar ρ_n α_n β_n lam_n θ =
      let a := thresholdStrategy θ v_n
      match ω with
      | SlotOutcome.silence => a * (v_n - ψ)
      | SlotOutcome.success =>
        if θ_cur < v_n then a * (v_n - ψ) else (1 - a) * v_rx - (1 + a) * ψ
      | SlotOutcome.collision =>
        if θ_cur < v_n then
          (1 - a) * lam_n - ψ * (ρBar - ρ_n) / α_n - ψ * a
        else
          -(ψ * (ρBar - ρ_n - β_n) / (α_n - β_n)) - ψ * a := by
  unfold semiBanditEstimate; rfl

/-- Evaluation of `semiBanditEstimate` on a silent slot. -/
@[simp]
theorem semiBanditEstimate_silence (ψ θ_cur v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) :
    semiBanditEstimate ψ θ_cur SlotOutcome.silence v_n v_rx ρBar ρ_n α_n β_n lam_n θ =
      thresholdStrategy θ v_n * (v_n - ψ) := by
  rw [semiBanditEstimate_def]

/-- Evaluation of `semiBanditEstimate` on a successful slot. -/
@[simp]
theorem semiBanditEstimate_success (ψ θ_cur v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) :
    semiBanditEstimate ψ θ_cur SlotOutcome.success v_n v_rx ρBar ρ_n α_n β_n lam_n θ =
      if θ_cur < v_n then
        thresholdStrategy θ v_n * (v_n - ψ)
      else
        (1 - thresholdStrategy θ v_n) * v_rx - (1 + thresholdStrategy θ v_n) * ψ := by
  rw [semiBanditEstimate_def]

/-- Evaluation of `semiBanditEstimate` on a collision slot. -/
@[simp]
theorem semiBanditEstimate_collision (ψ θ_cur v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) :
    semiBanditEstimate ψ θ_cur SlotOutcome.collision v_n v_rx ρBar ρ_n α_n β_n lam_n θ =
      if θ_cur < v_n then
        (1 - thresholdStrategy θ v_n) * lam_n - ψ * (ρBar - ρ_n) / α_n -
          ψ * thresholdStrategy θ v_n
      else
        -(ψ * (ρBar - ρ_n - β_n) / (α_n - β_n)) - ψ * thresholdStrategy θ v_n := by
  rw [semiBanditEstimate_def]

end SemiBanditEstimator

section PopulationStatisticsAndTheorem4

/-- Stationary transmission probability $\rho_m = \mathbb{E}[x_{m,V_m}]$ of a node with PMF
`q` using threshold `θ_m`. -/
noncomputable def nodeTxProb (V : Finset ℝ) (q : ℝ → ℝ) (θ_m : ℝ) : ℝ :=
  expectedTxProb V q (thresholdStrategy θ_m)

/-- Definitional equation for `nodeTxProb`. -/
theorem nodeTxProb_def (V : Finset ℝ) (q : ℝ → ℝ) (θ_m : ℝ) :
    nodeTxProb V q θ_m = expectedTxProb V q (thresholdStrategy θ_m) := by
  unfold nodeTxProb; rfl

/-- Aggregate network transmission rate $\bar{\rho} = \sum_{m \in \mathcal{N}} \rho_m$. -/
noncomputable def aggTxRate {ι : Type*} [Fintype ι] (V : Finset ℝ) (p : ι → ℝ → ℝ)
    (θ : ι → ℝ) : ℝ :=
  ∑ m : ι, nodeTxProb V (p m) (θ m)

/-- Definitional equation for `aggTxRate`. -/
theorem aggTxRate_def {ι : Type*} [Fintype ι] (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) :
    aggTxRate V p θ = ∑ m : ι, nodeTxProb V (p m) (θ m) := by
  unfold aggTxRate; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability $\alpha_n = 1 - \zeta_n$ that at least one node other than `n` transmits. -/
noncomputable def otherAnyTxProb (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  1 - otherSilenceProb V p (thresholdProfile θ) n

/-- Definitional equation for `otherAnyTxProb`. -/
theorem otherAnyTxProb_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    otherAnyTxProb V p θ n = 1 - otherSilenceProb V p (thresholdProfile θ) n := by
  unfold otherAnyTxProb; rfl

/-- Probability $\beta_n = \sum_{m \neq n} \rho_m \prod_{\ell \notin \{m, n\}} (1 - \rho_\ell)$
that exactly one node other than `n` transmits. -/
noncomputable def otherSingleSuccessProb (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ)
    (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.erase n,
    nodeTxProb V (p m) (θ m) *
      ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))

/-- Definitional equation for `otherSingleSuccessProb`. -/
theorem otherSingleSuccessProb_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    otherSingleSuccessProb V p θ n =
      ∑ m ∈ Finset.univ.erase n,
        nodeTxProb V (p m) (θ m) *
          ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l)) := by
  unfold otherSingleSuccessProb; rfl

/-- Expected successful VoI $\mu_{-n} = \sum_{m \neq n} \left(\sum_{u > \theta_m} u p_{m,u}\right)
\prod_{\ell \notin \{m, n\}} (1 - \rho_\ell)$ from opponents when `n` is silent. -/
noncomputable def otherSingleSuccessVoI (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ)
    (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.erase n,
    (∑ u ∈ V with θ m < u, u * p m u) *
      ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))

/-- Definitional equation for `otherSingleSuccessVoI`. -/
theorem otherSingleSuccessVoI_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    otherSingleSuccessVoI V p θ n =
      ∑ m ∈ Finset.univ.erase n,
        (∑ u ∈ V with θ m < u, u * p m u) *
          ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l)) := by
  unfold otherSingleSuccessVoI; rfl

/-- Conditional expected opponent VoI $\lambda_n = \mu_{-n} / \alpha_n$ given that at least one
node other than `n` transmits. -/
noncomputable def otherCondVoI (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) : ℝ :=
  otherSingleSuccessVoI V p θ n / otherAnyTxProb V p θ n

/-- Definitional equation for `otherCondVoI`. -/
theorem otherCondVoI_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    otherCondVoI V p θ n = otherSingleSuccessVoI V p θ n / otherAnyTxProb V p θ n := by
  unfold otherCondVoI; rfl

private lemma nodeTxProb_nonneg {V : Finset ℝ} {q : ℝ → ℝ} (θ_m : ℝ)
    (hq : ∀ v ∈ V, 0 ≤ q v) : 0 ≤ nodeTxProb V q θ_m :=
  expectedTxProb_nonneg hq (thresholdStrategy_mem_strategyBox V () θ_m)

private lemma nodeTxProb_le_one {V : Finset ℝ} {q : ℝ → ℝ} (θ_m : ℝ)
    (hq_nonneg : ∀ v ∈ V, 0 ≤ q v) (hq_sum : ∑ v ∈ V, q v = 1) :
    nodeTxProb V q θ_m ≤ 1 :=
  expectedTxProb_le_one hq_nonneg hq_sum (thresholdStrategy_mem_strategyBox V () θ_m)

private lemma aggTxRate_sub_self (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    aggTxRate V p θ - nodeTxProb V (p n) (θ n) =
      ∑ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m) := by
  rw [aggTxRate_def,
    ← Finset.add_sum_erase Finset.univ (fun m ↦ nodeTxProb V (p m) (θ m)) (Finset.mem_univ n)]
  ring

private lemma prod_one_sub_nodeTxProb_nonneg {α : Type*} {V : Finset ℝ} {p : α → ℝ → ℝ}
    (θ : α → ℝ) (s : Finset α) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v)
    (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    0 ≤ ∏ l ∈ s, (1 - nodeTxProb V (p l) (θ l)) :=
  Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (nodeTxProb_le_one (θ l) (hp_nonneg l) (hp_sum l))

private lemma otherSingleSuccessProb_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ)
    (n : ι) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    0 ≤ otherSingleSuccessProb V p θ n := by
  rw [otherSingleSuccessProb_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (nodeTxProb_nonneg (θ m) (hp_nonneg m))
    (prod_one_sub_nodeTxProb_nonneg θ _ hp_nonneg hp_sum)

private lemma bernoulli_tail_bounds {α : Type*} [DecidableEq α] {s : Finset α} {ρ : α → ℝ}
    (hρ : ∀ l ∈ s, 0 ≤ ρ l ∧ ρ l ≤ 1) :
    0 ≤ 1 - (∏ l ∈ s, (1 - ρ l)) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) ∧
      2 * (1 - (∏ l ∈ s, (1 - ρ l)) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l))) ≤
        (∑ m ∈ s, ρ m) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) ∧
      (1 - (∏ l ∈ s, (1 - ρ l)) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) = 0 →
        (∑ m ∈ s, ρ m) - (∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)) = 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hρs : ∀ l ∈ s, 0 ≤ ρ l ∧ ρ l ≤ 1 := fun l hl ↦ hρ l (Finset.mem_insert_of_mem hl)
    obtain ⟨ih1, ih2, ih3⟩ := ih hρs
    have hρa0 : 0 ≤ ρ a := (hρ a (Finset.mem_insert_self a s)).1
    have hB_nonneg : 0 ≤ ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l) :=
      Finset.sum_nonneg fun m hm ↦ mul_nonneg (hρs m hm).1
        (Finset.prod_nonneg fun l hl ↦ sub_nonneg.mpr (hρs l (Finset.mem_of_mem_erase hl)).2)
    have hB_ins :
        ∑ m ∈ insert a s, ρ m * ∏ l ∈ (insert a s).erase m, (1 - ρ l) =
          ρ a * (∏ l ∈ s, (1 - ρ l)) +
            (1 - ρ a) * ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
      rw [Finset.erase_insert_of_ne ham,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert ha, hB_ins, Finset.sum_insert ha]
    set P := ∏ l ∈ s, (1 - ρ l)
    set B := ∑ m ∈ s, ρ m * ∏ l ∈ s.erase m, (1 - ρ l)
    set R := ∑ m ∈ s, ρ m
    have hD_eq : 1 - ((1 - ρ a) * P) - (ρ a * P + (1 - ρ a) * B) = (1 - P - B) + ρ a * B := by
      ring
    have hE_eq :
        (ρ a + R) - (ρ a * P + (1 - ρ a) * B) =
          (R - B) + ρ a * (1 - P - B) + 2 * (ρ a * B) := by
      ring
    rw [hD_eq, hE_eq]
    have hmul_ab : 0 ≤ ρ a * B := mul_nonneg hρa0 hB_nonneg
    refine ⟨add_nonneg ih1 hmul_ab, ?_, fun h0 ↦ ?_⟩
    · have hmul : 0 ≤ ρ a * (1 - P - B) := mul_nonneg hρa0 ih1
      linarith
    · have hD0 : 1 - P - B = 0 := by linarith
      have hab0 : ρ a * B = 0 := by linarith
      rw [ih3 hD0, hD0, hab0]; ring

private lemma otherAnyTxProb_sub_single_bounds {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ)
    (n : ι) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    0 ≤ otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n ∧
      2 * (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) ≤
        aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n ∧
      (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n = 0 →
        aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n = 0) := by
  have h := bernoulli_tail_bounds (s := Finset.univ.erase n)
    (ρ := fun l ↦ nodeTxProb V (p l) (θ l)) fun l _ ↦
      ⟨nodeTxProb_nonneg (θ l) (hp_nonneg l),
       nodeTxProb_le_one (θ l) (hp_nonneg l) (hp_sum l)⟩
  have hP :
      ∏ l ∈ Finset.univ.erase n, (1 - nodeTxProb V (p l) (θ l)) =
        otherSilenceProb V p (thresholdProfile θ) n := by
    rw [otherSilenceProb_def]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [nodeTxProb_def, thresholdProfile_def]
  have hB :
      ∑ m ∈ Finset.univ.erase n,
          nodeTxProb V (p m) (θ m) *
            ∏ l ∈ (Finset.univ.erase n).erase m, (1 - nodeTxProb V (p l) (θ l)) =
        otherSingleSuccessProb V p θ n := by
    rw [otherSingleSuccessProb_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.erase_right_comm]
  rw [otherAnyTxProb_def, aggTxRate_sub_self, ← hP, ← hB]
  exact h

private lemma otherAnyTxProb_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ) (n : ι)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    0 ≤ otherAnyTxProb V p θ n := by
  linarith [otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum,
    (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).1]

private lemma otherAnyTxProb_mul_condVoI_eq {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ) (n : ι)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    otherAnyTxProb V p θ n * otherCondVoI V p θ n = otherSingleSuccessVoI V p θ n := by
  by_cases hα : otherAnyTxProb V p θ n = 0
  · rw [hα, zero_mul]
    have hζ : otherSilenceProb V p (thresholdProfile θ) n = 1 := by
      rw [otherAnyTxProb_def] at hα; linarith
    have hprod_eq : ∏ l ∈ Finset.univ.erase n, (1 - nodeTxProb V (p l) (θ l)) = 1 := by
      rw [otherSilenceProb_def] at hζ
      simpa only [nodeTxProb_def, thresholdProfile_def] using hζ
    have hρ_zero : ∀ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m) = 0 := by
      by_contra hnot; push Not at hnot
      obtain ⟨m₀, hm₀, hm₀_ne⟩ := hnot
      have hm₀_pos : 0 < nodeTxProb V (p m₀) (θ m₀) :=
        lt_of_le_of_ne (nodeTxProb_nonneg (θ m₀) (hp_nonneg m₀)) (Ne.symm hm₀_ne)
      have hrem_le :
          ∏ l ∈ (Finset.univ.erase n).erase m₀, (1 - nodeTxProb V (p l) (θ l)) ≤ 1 := by
        have hx_box : ∀ l, ∀ v ∈ V,
            0 ≤ Function.update (thresholdProfile θ) m₀ (fun _ ↦ 0) l v ∧
              Function.update (thresholdProfile θ) m₀ (fun _ ↦ 0) l v ≤ 1 := by
          intro l v hv
          by_cases hlm : l = m₀
          · subst hlm; simp
          · rw [Function.update_of_ne hlm, thresholdProfile_def]
            exact thresholdStrategy_mem_strategyBox V l (θ l) v hv
        have h := otherSilenceProb_le_one (V := V) (p := p)
          (x := Function.update (thresholdProfile θ) m₀ (fun _ ↦ 0)) hp_nonneg hp_sum hx_box n
        rw [otherSilenceProb_def, ← Finset.mul_prod_erase (Finset.univ.erase n) _ hm₀,
          Function.update_self, expectedTxProb_def] at h
        simp only [mul_zero, Finset.sum_const_zero, sub_zero, one_mul] at h
        have hcongr :
            ∏ l ∈ (Finset.univ.erase n).erase m₀,
                (1 - expectedTxProb V (p l)
                  (Function.update (thresholdProfile θ) m₀ (fun _ ↦ 0) l)) =
              ∏ l ∈ (Finset.univ.erase n).erase m₀, (1 - nodeTxProb V (p l) (θ l)) :=
          Finset.prod_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), nodeTxProb_def,
              thresholdProfile_def]
        rwa [hcongr] at h
      have hsub_le :
          ∏ l ∈ Finset.univ.erase n, (1 - nodeTxProb V (p l) (θ l)) ≤
            1 - nodeTxProb V (p m₀) (θ m₀) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase n) _ hm₀]
        exact mul_le_of_le_one_right
          (sub_nonneg.mpr (nodeTxProb_le_one (θ m₀) (hp_nonneg m₀) (hp_sum m₀))) hrem_le
      linarith
    symm; rw [otherSingleSuccessVoI_def]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hρm := hρ_zero m hm
    rw [nodeTxProb_def, expectedTxProb_thresholdStrategy] at hρm
    have hpm_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u hu ↦ hp_nonneg m u (Finset.mem_filter.mp hu).1)).mp hρm
    have hnum_zero : ∑ u ∈ V with θ m < u, u * p m u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hpm_zero u hu, mul_zero]
    rw [hnum_zero, zero_mul]
  · rw [otherCondVoI_def, mul_div_cancel₀ _ hα]

private lemma otherAnyTxProb_mul_div_agg_eq {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ) (n : ι)
    (ψ : ℝ) (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    otherAnyTxProb V p θ n * (ψ * (aggTxRate V p θ - nodeTxProb V (p n) (θ n)) /
      otherAnyTxProb V p θ n) = ψ * (aggTxRate V p θ - nodeTxProb V (p n) (θ n)) := by
  by_cases hα : otherAnyTxProb V p θ n = 0
  · rw [hα, zero_mul]
    obtain ⟨h1, _, h3⟩ := otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum
    have hβ0 := otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum
    have hE0 := h3 (by linarith)
    rw [show aggTxRate V p θ - nodeTxProb V (p n) (θ n) = 0 by linarith, mul_zero]
  · exact mul_div_cancel₀ _ hα

private lemma collProb_mul_div_eq {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ) (n : ι) (ψ : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) *
      (ψ * (aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n) /
        (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n)) =
      ψ * (aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n) := by
  by_cases hD : otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n = 0
  · rw [hD, zero_mul, (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).2.2 hD, mul_zero]
  · exact mul_div_cancel₀ _ hD

private noncomputable def oppSingleWeight (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ)
    (n m : ι) (u : ℝ) : ℝ :=
  p m u * thresholdStrategy (θ m) u *
    ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))

private noncomputable def oppExpectedMoment
    (est : SlotOutcome → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ) : ℝ :=
  let ρBar := aggTxRate V p θ
  let ρn := nodeTxProb V (p n) (θ n)
  let α := otherAnyTxProb V p θ n
  let β := otherSingleSuccessProb V p θ n
  let lam := otherCondVoI V p θ n
  otherSilenceProb V p (thresholdProfile θ) n *
      g (est (if θ n < v_n then SlotOutcome.success else SlotOutcome.silence)
        v_n (if θ n < v_n then v_n else 0) ρBar ρn α β lam θ_cand) +
    (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
      oppSingleWeight V p θ n m u *
        g (est (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success)
          v_n u ρBar ρn α β lam θ_cand)) +
    (α - β) * g (est SlotOutcome.collision v_n 0 ρBar ρn α β lam θ_cand)

private lemma sum_oppSingleWeight (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u =
      otherSingleSuccessProb V p θ n := by
  rw [otherSingleSuccessProb_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [oppSingleWeight, ← Finset.sum_mul, nodeTxProb_def, expectedTxProb_def]

private lemma sum_oppSingleWeight_mul_u (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u * u =
      otherSingleSuccessVoI V p θ n := by
  rw [otherSingleSuccessVoI_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum :
      ∑ u ∈ V, oppSingleWeight V p θ n m u * u =
        (∑ u ∈ V, u * p m u * thresholdStrategy (θ m) u) *
          ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by simp only [oppSingleWeight]; ring
  rw [hsum, sum_mul_thresholdStrategy]

/-- Conditional expectation of Algorithm 2's semi-bandit reward estimator at candidate threshold
`θ_cand`, given node `n`'s realized VoI `v_n`. -/
noncomputable def condExpectedSemiBanditEstimate (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ) : ℝ :=
  oppExpectedMoment (semiBanditEstimate ψ (θ n)) id V p θ n v_n θ_cand

/-- Definitional equation for `condExpectedSemiBanditEstimate`. -/
theorem condExpectedSemiBanditEstimate_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ) :
    condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand =
      otherSilenceProb V p (thresholdProfile θ) n *
          semiBanditEstimate ψ (θ n)
            (if θ n < v_n then SlotOutcome.success else SlotOutcome.silence)
            v_n (if θ n < v_n then v_n else 0)
            (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
            (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
            (otherCondVoI V p θ n) θ_cand +
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          p m u * thresholdStrategy (θ m) u *
            (∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))) *
            semiBanditEstimate ψ (θ n)
              (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success)
              v_n u
              (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
              (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
              (otherCondVoI V p θ n) θ_cand) +
        (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) *
          semiBanditEstimate ψ (θ n) SlotOutcome.collision v_n 0
            (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
            (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
            (otherCondVoI V p θ n) θ_cand := by
  unfold condExpectedSemiBanditEstimate oppExpectedMoment oppSingleWeight; rfl

/-- **Theorem 4 (`th:bandit`), part 1a — Conditional unbiasedness**: for every realized VoI
`v_n : ℝ` and candidate threshold `θ_cand : ℝ`, the conditional expectation of Algorithm 2's
estimator equals node `n`'s conditional expected network reward at threshold `θ_cand`. -/
theorem condExpectedSemiBanditEstimate_eq {V : Finset ℝ} {p : ι → ℝ → ℝ} (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand =
      thresholdStrategy θ_cand v_n * v_n * otherSilenceProb V p (thresholdProfile θ) n +
        (1 - thresholdStrategy θ_cand v_n) * otherSingleSuccessVoI V p θ n -
        ψ * (thresholdStrategy θ_cand v_n +
          ∑ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m)) := by
  set a := thresholdStrategy θ_cand v_n
  set ζ := otherSilenceProb V p (thresholdProfile θ) n
  set α := otherAnyTxProb V p θ n
  set β := otherSingleSuccessProb V p θ n
  set μ := otherSingleSuccessVoI V p θ n
  set lam := otherCondVoI V p θ n
  set ρBar := aggTxRate V p θ
  set ρn := nodeTxProb V (p n) (θ n)
  have hζα : ζ + α = 1 := by rw [show α = 1 - ζ from otherAnyTxProb_def V p θ n]; ring
  have hR : ρBar - ρn = ∑ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m) :=
    aggTxRate_sub_self V p θ n
  unfold condExpectedSemiBanditEstimate oppExpectedMoment
  dsimp only [id_eq]
  by_cases htx : θ n < v_n
  · simp only [htx, ↓reduceIte, semiBanditEstimate_success, semiBanditEstimate_collision]
    set C := (1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a
    have hsum_single :
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u * C) = β * C := by
      have h1 :
          (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u * C) =
            (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) * C := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
      rw [h1, sum_oppSingleWeight]
    rw [hsum_single, add_assoc, show β * C + (α - β) * C = α * C by ring]
    have hαC : α * C = (1 - a) * μ - ψ * (ρBar - ρn) - α * (ψ * a) := by
      calc
        α * ((1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a)
          = (1 - a) * (α * lam) - α * (ψ * (ρBar - ρn) / α) - α * (ψ * a) := by ring
        _ = (1 - a) * μ - ψ * (ρBar - ρn) - α * (ψ * a) := by
              rw [otherAnyTxProb_mul_condVoI_eq θ n hp_nonneg hp_sum,
                otherAnyTxProb_mul_div_agg_eq θ n ψ hp_nonneg hp_sum]
    rw [hαC, ← hR]
    calc
      ζ * (a * (v_n - ψ)) + ((1 - a) * μ - ψ * (ρBar - ρn) - α * (ψ * a))
        = a * v_n * ζ + (1 - a) * μ - ψ * ((ζ + α) * a + (ρBar - ρn)) := by ring
      _ = a * v_n * ζ + (1 - a) * μ - ψ * (a + (ρBar - ρn)) := by rw [hζα, one_mul]
  · simp only [htx, ↓reduceIte, semiBanditEstimate_silence, semiBanditEstimate_success,
      semiBanditEstimate_collision]
    have hsum_single :
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          oppSingleWeight V p θ n m u * ((1 - a) * u - (1 + a) * ψ)) =
          (1 - a) * μ - (1 + a) * ψ * β := by
      have hterm : ∀ m ∈ Finset.univ.erase n, ∀ u ∈ V,
          oppSingleWeight V p θ n m u * ((1 - a) * u - (1 + a) * ψ) =
            (1 - a) * (oppSingleWeight V p θ n m u * u) -
              (1 + a) * ψ * oppSingleWeight V p θ n m u := fun m _ u _ ↦ by ring
      rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun u hu ↦ hterm m hm u hu]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_oppSingleWeight_mul_u, sum_oppSingleWeight]
    have hcoll_term :
        (α - β) * (-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a) =
          -(ψ * (ρBar - ρn - β)) - (α - β) * (ψ * a) := by
      calc
        (α - β) * (-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a)
          = -((α - β) * (ψ * (ρBar - ρn - β) / (α - β))) - (α - β) * (ψ * a) := by ring
        _ = -(ψ * (ρBar - ρn - β)) - (α - β) * (ψ * a) := by
              rw [collProb_mul_div_eq θ n ψ hp_nonneg hp_sum]
    rw [hsum_single, hcoll_term, ← hR]
    calc
      ζ * (a * (v_n - ψ)) + ((1 - a) * μ - (1 + a) * ψ * β) +
          (-(ψ * (ρBar - ρn - β)) - (α - β) * (ψ * a))
        = a * v_n * ζ + (1 - a) * μ - ψ * ((ζ + α) * a + (ρBar - ρn)) := by ring
      _ = a * v_n * ζ + (1 - a) * μ - ψ * (a + (ρBar - ρn)) := by rw [hζα, one_mul]

/-- Unconditional expectation of Algorithm 2's semi-bandit reward estimator at candidate
threshold `θ_cand` over node `n`'s VoI distribution `p n` on `V`. -/
noncomputable def expectedSemiBanditEstimate (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) : ℝ :=
  ∑ v_n ∈ V, p n v_n * condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand

/-- Definitional equation for `expectedSemiBanditEstimate`. -/
theorem expectedSemiBanditEstimate_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    expectedSemiBanditEstimate V p ψ θ n θ_cand =
      ∑ v_n ∈ V, p n v_n * condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand := by
  unfold expectedSemiBanditEstimate; rfl

/-- **Theorem 4 (`th:bandit`), part 1b — Unconditional unbiasedness**: for every candidate
threshold `θ_cand : ℝ`, the expected value of Algorithm 2's semi-bandit estimate equals the
exact expected network reward `thresholdExpectedReward V p ψ (Function.update θ n θ_cand)`. -/
theorem expected_semiBanditEstimate_eq_thresholdExpectedReward {V : Finset ℝ}
    {p : ι → ℝ → ℝ} (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    expectedSemiBanditEstimate V p ψ θ n θ_cand =
      thresholdExpectedReward V p ψ (Function.update θ n θ_cand) := by
  have hprof :
      thresholdProfile (Function.update θ n θ_cand) =
        Function.update (thresholdProfile θ) n (thresholdStrategy θ_cand) := by
    funext m
    by_cases hmn : m = n
    · subst hmn; simp [thresholdProfile_def]
    · simp [thresholdProfile_def, Function.update_of_ne hmn]
  rw [thresholdExpectedReward_def, hprof,
    expectedReward_update_eq V p ψ (thresholdProfile θ) n (thresholdStrategy θ_cand)]
  have hA :
      (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
        u * (∏ l ∈ (Finset.univ.erase m).erase n,
          (1 - expectedTxProb V (p l) (thresholdProfile θ l))) * p m u *
          thresholdProfile θ m u) = otherSingleSuccessVoI V p θ n := by
    rw [otherSingleSuccessVoI_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod :
        (∏ l ∈ (Finset.univ.erase m).erase n,
          (1 - expectedTxProb V (p l) (thresholdProfile θ l))) =
          ∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l)) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [nodeTxProb_def, thresholdProfile_def]
    rw [hprod, ← sum_mul_thresholdStrategy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [thresholdProfile_def]; ring
  have htx_other :
      (∑ m ∈ Finset.univ.erase n, expectedTxProb V (p m) (thresholdProfile θ m)) =
        ∑ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [nodeTxProb_def, thresholdProfile_def]
  rw [hA, htx_other, expectedSemiBanditEstimate_def]
  simp_rw [condExpectedSemiBanditEstimate_eq ψ θ n _ θ_cand hp_nonneg hp_sum]
  set ζ := otherSilenceProb V p (thresholdProfile θ) n
  set μ := otherSingleSuccessVoI V p θ n
  set R := ∑ m ∈ Finset.univ.erase n, nodeTxProb V (p m) (θ m)
  have hsplit :
      (∑ v ∈ V, p n v *
        (thresholdStrategy θ_cand v * v * ζ + (1 - thresholdStrategy θ_cand v) * μ -
          ψ * (thresholdStrategy θ_cand v + R))) =
        (∑ v ∈ V, v * ζ * p n v * thresholdStrategy θ_cand v) + (∑ v ∈ V, p n v) * μ -
          (∑ v ∈ V, p n v * thresholdStrategy θ_cand v) * μ -
          ψ * (∑ v ∈ V, p n v * thresholdStrategy θ_cand v) - ψ * ((∑ v ∈ V, p n v) * R) := by
    have hterm : ∀ v ∈ V,
        p n v * (thresholdStrategy θ_cand v * v * ζ + (1 - thresholdStrategy θ_cand v) * μ -
          ψ * (thresholdStrategy θ_cand v + R)) =
          v * ζ * p n v * thresholdStrategy θ_cand v + p n v * μ -
            p n v * thresholdStrategy θ_cand v * μ -
            ψ * (p n v * thresholdStrategy θ_cand v) - ψ * (p n v * R) := fun v _ ↦ by ring
    rw [Finset.sum_congr rfl fun v hv ↦ hterm v hv]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsplit, hp_sum n, one_mul, one_mul]
  have hterm2 : ∀ v ∈ V,
      (v * ζ - μ - ψ) * p n v * thresholdStrategy θ_cand v =
        v * ζ * p n v * thresholdStrategy θ_cand v - p n v * thresholdStrategy θ_cand v * μ -
          ψ * (p n v * thresholdStrategy θ_cand v) := fun v _ ↦ by ring
  rw [Finset.sum_congr rfl fun v hv ↦ hterm2 v hv]
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Second moment $\mathbb{E}[(\hat{r}_n(\theta_{\mathrm{cand}}))^2]$ of Algorithm 2's
semi-bandit estimator over the discrete product outcome space. -/
noncomputable def semiBanditEstimateSecondMoment (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) : ℝ :=
  ∑ v_n ∈ V, p n v_n * oppExpectedMoment (semiBanditEstimate ψ (θ n)) (· ^ 2) V p θ n v_n θ_cand

/-- Definitional equation for `semiBanditEstimateSecondMoment`. -/
theorem semiBanditEstimateSecondMoment_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    semiBanditEstimateSecondMoment V p ψ θ n θ_cand =
      ∑ v_n ∈ V, p n v_n *
        (otherSilenceProb V p (thresholdProfile θ) n *
            (semiBanditEstimate ψ (θ n)
              (if θ n < v_n then SlotOutcome.success else SlotOutcome.silence)
              v_n (if θ n < v_n then v_n else 0)
              (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
              (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
              (otherCondVoI V p θ n) θ_cand) ^ 2 +
          (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
            p m u * thresholdStrategy (θ m) u *
              (∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))) *
              (semiBanditEstimate ψ (θ n)
                (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success)
                v_n u
                (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
                (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
                (otherCondVoI V p θ n) θ_cand) ^ 2) +
          (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) *
            (semiBanditEstimate ψ (θ n) SlotOutcome.collision v_n 0
              (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
              (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
              (otherCondVoI V p θ n) θ_cand) ^ 2) := by
  unfold semiBanditEstimateSecondMoment oppExpectedMoment oppSingleWeight; rfl

/-- Variance $\mathrm{Var}(\hat{r}_n(\theta_{\mathrm{cand}})) =
\mathbb{E}[\hat{r}_n(\theta_{\mathrm{cand}})^2] -
(\mathbb{E}[\hat{r}_n(\theta_{\mathrm{cand}})])^2$ of Algorithm 2's semi-bandit estimator. -/
noncomputable def semiBanditEstimateVariance (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) : ℝ :=
  semiBanditEstimateSecondMoment V p ψ θ n θ_cand -
    (expectedSemiBanditEstimate V p ψ θ n θ_cand) ^ 2

/-- Definitional equation for `semiBanditEstimateVariance`. -/
theorem semiBanditEstimateVariance_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ) :
    semiBanditEstimateVariance V p ψ θ n θ_cand =
      semiBanditEstimateSecondMoment V p ψ θ n θ_cand -
        (expectedSemiBanditEstimate V p ψ θ n θ_cand) ^ 2 := by
  unfold semiBanditEstimateVariance; rfl

private lemma oppProb_sum_eq_one (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) :
    otherSilenceProb V p (thresholdProfile θ) n +
      (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) +
      (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) = 1 := by
  rw [sum_oppSingleWeight, otherAnyTxProb_def]; ring

private lemma oppSingleWeight_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} (θ : ι → ℝ)
    (n m : ι) {u : ℝ} (hu : u ∈ V) (hp_nonneg : ∀ l, ∀ v ∈ V, 0 ≤ p l v)
    (hp_sum : ∀ l, ∑ v ∈ V, p l v = 1) :
    0 ≤ oppSingleWeight V p θ n m u :=
  mul_nonneg (mul_nonneg (hp_nonneg m u hu)
    (thresholdStrategy_mem_strategyBox V () (θ m) u hu).1)
    (prod_one_sub_nodeTxProb_nonneg θ _ hp_nonneg hp_sum)

private lemma oppExpectedMoment_centered
    (est : SlotOutcome → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (V : Finset ℝ) (p : ι → ℝ → ℝ) (θ : ι → ℝ) (n : ι) (v_n θ_cand μ : ℝ) :
    oppExpectedMoment (fun ω a b c d e f g h ↦ est ω a b c d e f g h - μ) (· ^ 2)
        V p θ n v_n θ_cand =
      oppExpectedMoment est (· ^ 2) V p θ n v_n θ_cand -
        2 * μ * oppExpectedMoment est id V p θ n v_n θ_cand + μ ^ 2 := by
  unfold oppExpectedMoment
  dsimp only [id_eq]
  set ζ := otherSilenceProb V p (thresholdProfile θ) n
  set D := otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n
  set ω_sil := if θ n < v_n then SlotOutcome.success else SlotOutcome.silence
  set ω_succ := if θ n < v_n then SlotOutcome.collision else SlotOutcome.success
  set v_sil := if θ n < v_n then v_n else 0
  set ρBar := aggTxRate V p θ
  set ρn := nodeTxProb V (p n) (θ n)
  set α := otherAnyTxProb V p θ n
  set β := otherSingleSuccessProb V p θ n
  set lam := otherCondVoI V p θ n
  have hterm : ∀ m ∈ Finset.univ.erase n, ∀ u ∈ V,
      oppSingleWeight V p θ n m u * (est ω_succ v_n u ρBar ρn α β lam θ_cand - μ) ^ 2 =
        oppSingleWeight V p θ n m u * (est ω_succ v_n u ρBar ρn α β lam θ_cand) ^ 2 -
          2 * μ * (oppSingleWeight V p θ n m u * est ω_succ v_n u ρBar ρn α β lam θ_cand) +
          oppSingleWeight V p θ n m u * μ ^ 2 := fun m _ u _ ↦ by ring
  rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun u hu ↦ hterm m hm u hu]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hm2 :
      (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          2 * μ * (oppSingleWeight V p θ n m u * est ω_succ v_n u ρBar ρn α β lam θ_cand)) =
        2 * μ * ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          oppSingleWeight V p θ n m u * est ω_succ v_n u ρBar ρn α β lam θ_cand := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  have hmsq :
      (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u * μ ^ 2) =
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) * μ ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hm2, hmsq]
  have hopp1 := oppProb_sum_eq_one V p θ n
  calc
    ζ * (est ω_sil v_n v_sil ρBar ρn α β lam θ_cand - μ) ^ 2 +
        ((∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
            oppSingleWeight V p θ n m u * (est ω_succ v_n u ρBar ρn α β lam θ_cand) ^ 2) -
          2 * μ * (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
            oppSingleWeight V p θ n m u * est ω_succ v_n u ρBar ρn α β lam θ_cand) +
          (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) * μ ^ 2) +
        D * (est SlotOutcome.collision v_n 0 ρBar ρn α β lam θ_cand - μ) ^ 2
      = (ζ * (est ω_sil v_n v_sil ρBar ρn α β lam θ_cand) ^ 2 +
          (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
            oppSingleWeight V p θ n m u * (est ω_succ v_n u ρBar ρn α β lam θ_cand) ^ 2) +
          D * (est SlotOutcome.collision v_n 0 ρBar ρn α β lam θ_cand) ^ 2) -
          2 * μ * (ζ * est ω_sil v_n v_sil ρBar ρn α β lam θ_cand +
            (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
              oppSingleWeight V p θ n m u * est ω_succ v_n u ρBar ρn α β lam θ_cand) +
            D * est SlotOutcome.collision v_n 0 ρBar ρn α β lam θ_cand) +
          (ζ + (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) + D) * μ ^ 2 := by
          ring
    _ = _ := by rw [hopp1, one_mul]

/-- **Theorem 4 (`th:bandit`), part 2a — Variance nonnegativity**: the variance of Algorithm 2's
semi-bandit estimator is always nonnegative. -/
theorem semiBanditEstimateVariance_nonneg {V : Finset ℝ} {p : ι → ℝ → ℝ} (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    0 ≤ semiBanditEstimateVariance V p ψ θ n θ_cand := by
  set μ := expectedSemiBanditEstimate V p ψ θ n θ_cand
  have hnonneg :
      0 ≤ ∑ v_n ∈ V, p n v_n *
        oppExpectedMoment
          (fun ω a b c d e f g h ↦ semiBanditEstimate ψ (θ n) ω a b c d e f g h - μ)
          (· ^ 2) V p θ n v_n θ_cand := by
    refine Finset.sum_nonneg fun v_n hv ↦ mul_nonneg (hp_nonneg n v_n hv) ?_
    unfold oppExpectedMoment
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (otherSilenceProb_nonneg hp_nonneg hp_sum
        (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) n) (sq_nonneg _)
    · exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun u hu ↦
        mul_nonneg (oppSingleWeight_nonneg θ n m hu hp_nonneg hp_sum) (sq_nonneg _)
    · exact mul_nonneg (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).1 (sq_nonneg _)
  have heq :
      (∑ v_n ∈ V, p n v_n *
        oppExpectedMoment
          (fun ω a b c d e f g h ↦ semiBanditEstimate ψ (θ n) ω a b c d e f g h - μ)
          (· ^ 2) V p θ n v_n θ_cand) = semiBanditEstimateVariance V p ψ θ n θ_cand := by
    simp_rw [oppExpectedMoment_centered]
    have hterm : ∀ v_n ∈ V,
        p n v_n * (oppExpectedMoment (semiBanditEstimate ψ (θ n)) (· ^ 2) V p θ n v_n θ_cand -
          2 * μ * oppExpectedMoment (semiBanditEstimate ψ (θ n)) id V p θ n v_n θ_cand + μ ^ 2) =
          p n v_n * oppExpectedMoment (semiBanditEstimate ψ (θ n)) (· ^ 2) V p θ n v_n θ_cand -
          2 * μ * (p n v_n * condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand) +
          p n v_n * μ ^ 2 := fun v_n _ ↦ by unfold condExpectedSemiBanditEstimate; ring
    rw [Finset.sum_congr rfl fun v_n hv ↦ hterm v_n hv]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hp_sum n, one_mul, semiBanditEstimateVariance_def]
    change semiBanditEstimateSecondMoment V p ψ θ n θ_cand - 2 * μ * μ + μ ^ 2 =
      semiBanditEstimateSecondMoment V p ψ θ n θ_cand - μ ^ 2
    ring
  linarith

private lemma abs_mul_sub_le {a v ψ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |a * (v - ψ)| ≤ |v| + |ψ| := by
  rw [abs_mul, abs_of_nonneg ha0]
  exact (mul_le_mul ha1 ((abs_sub v ψ).trans le_rfl) (abs_nonneg _) zero_le_one).trans
    (by rw [one_mul])

private lemma abs_sub_combo_le {a x ψ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |(1 - a) * x - (1 + a) * ψ| ≤ |x| + 2 * |ψ| := by
  have htri : |(1 - a) * x - (1 + a) * ψ| ≤ (1 - a) * |x| + (1 + a) * |ψ| :=
    (abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1),
        abs_of_nonneg (by linarith : 0 ≤ 1 + a)])
  linarith [mul_le_of_le_one_left (abs_nonneg x) (by linarith : 1 - a ≤ 1),
    mul_le_mul_of_nonneg_right (by linarith : 1 + a ≤ 2) (abs_nonneg ψ)]

private lemma abs_semiBanditEstimate_le {V : Finset ℝ} (hV : V.Nonempty)
    {p : ι → ℝ → ℝ} (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    {v_n v_rx : ℝ} (hvn : v_n ∈ V) (hvrx : |v_rx| ≤ V.sup' hV abs) (ω : SlotOutcome)
    (hω : ω = SlotOutcome.collision →
      if θ n < v_n then 0 < otherAnyTxProb V p θ n
      else 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) :
    |semiBanditEstimate ψ (θ n) ω v_n v_rx (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
      (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
      (otherCondVoI V p θ n) θ_cand| ≤
      V.sup' hV abs + |otherCondVoI V p θ n| +
        |ψ| * (2 +
          (if 0 < otherAnyTxProb V p θ n then
            aggTxRate V p θ / otherAnyTxProb V p θ n else 0) +
          (if 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n then
            aggTxRate V p θ / (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n)
          else 0)) := by
  set M_V := V.sup' hV abs; set lam := otherCondVoI V p θ n; set ρBar := aggTxRate V p θ
  set ρn := nodeTxProb V (p n) (θ n); set α := otherAnyTxProb V p θ n
  set β := otherSingleSuccessProb V p θ n; set a := thresholdStrategy θ_cand v_n
  set t1 : ℝ := if 0 < α then ρBar / α else 0
  set t2 : ℝ := if 0 < α - β then ρBar / (α - β) else 0
  have hvn_le : |v_n| ≤ M_V := V.le_sup' abs hvn
  have hM0 : 0 ≤ M_V := (abs_nonneg v_n).trans hvn_le
  have ha := thresholdStrategy_mem_strategyBox V () θ_cand v_n hvn
  have hρn0 : 0 ≤ ρn := nodeTxProb_nonneg (θ n) (hp_nonneg n)
  have hβ0 : 0 ≤ β := otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum
  have hα0 : 0 ≤ α := otherAnyTxProb_nonneg θ n hp_nonneg hp_sum
  have hD0 : 0 ≤ α - β := (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).1
  have hR0 : 0 ≤ ρBar - ρn := by
    rw [aggTxRate_sub_self]; exact Finset.sum_nonneg fun m _ ↦ nodeTxProb_nonneg (θ m) (hp_nonneg m)
  have hE0 : 0 ≤ ρBar - ρn - β := by
    linarith [(otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).2]
  have hρBar0 : 0 ≤ ρBar := by linarith
  have ht1_nonneg : 0 ≤ t1 := by dsimp only [t1]; split_ifs <;> positivity
  have ht2_nonneg : 0 ≤ t2 := by dsimp only [t2]; split_ifs <;> positivity
  have hbase : M_V + |ψ| ≤ M_V + |lam| + |ψ| * (2 + t1 + t2) := by
    linarith [abs_nonneg lam,
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 + t1 + t2 by linarith) (abs_nonneg ψ)]
  cases ω with
  | silence =>
    rw [semiBanditEstimate_silence]
    exact ((abs_mul_sub_le ha.1 ha.2).trans (add_le_add hvn_le le_rfl)).trans hbase
  | success =>
    rw [semiBanditEstimate_success]
    split_ifs
    · exact ((abs_mul_sub_le ha.1 ha.2).trans (add_le_add hvn_le le_rfl)).trans hbase
    · have := mul_le_mul_of_nonneg_left (show 2 ≤ 2 + t1 + t2 by linarith) (abs_nonneg ψ)
      linarith [abs_sub_combo_le (x := v_rx) (ψ := ψ) ha.1 ha.2, abs_nonneg lam]
  | collision =>
    rw [semiBanditEstimate_collision]
    split_ifs with htx
    · have hα_pos : 0 < α := by simpa only [htx, ↓reduceIte] using hω rfl
      have hdiv1 : (ρBar - ρn) / α ≤ t1 := by
        rw [show t1 = ρBar / α from ite_eq_left_iff.mpr fun h ↦ absurd hα_pos h]
        exact div_le_div_of_nonneg_right (by linarith) hα0
      have htri : |(1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a| ≤
          (1 - a) * |lam| + |ψ| * ((ρBar - ρn) / α) + |ψ| * a :=
        ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq (by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha.2), mul_div_assoc, abs_mul,
            abs_of_nonneg (div_nonneg hR0 hα0), abs_mul, abs_of_nonneg ha.1])
      have hψ := mul_le_mul_of_nonneg_left
        (show (ρBar - ρn) / α + a ≤ 2 + t1 + t2 by linarith [ha.2]) (abs_nonneg ψ)
      rw [mul_add] at hψ
      change |(1 - a) * lam - ψ * (ρBar - ρn) / α - ψ * a| ≤ M_V + |lam| + |ψ| * (2 + t1 + t2)
      linarith [mul_le_of_le_one_left (abs_nonneg lam) (by linarith [ha.1] : 1 - a ≤ 1)]
    · have hD_pos : 0 < α - β := by simpa only [htx, ↓reduceIte] using hω rfl
      have hdiv2 : (ρBar - ρn - β) / (α - β) ≤ t2 := by
        rw [show t2 = ρBar / (α - β) from ite_eq_left_iff.mpr fun h ↦ absurd hD_pos h]
        exact div_le_div_of_nonneg_right (by linarith) hD0
      have htri : |-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a| ≤
          |ψ| * ((ρBar - ρn - β) / (α - β)) + |ψ| * a :=
        (abs_sub _ _).trans_eq (by
          rw [abs_neg, mul_div_assoc, abs_mul,
            abs_of_nonneg (div_nonneg hE0 hD0), abs_mul, abs_of_nonneg ha.1])
      have hψ := mul_le_mul_of_nonneg_left
        (show (ρBar - ρn - β) / (α - β) + a ≤ 2 + t1 + t2 by linarith [ha.2]) (abs_nonneg ψ)
      rw [mul_add] at hψ
      change |-(ψ * (ρBar - ρn - β) / (α - β)) - ψ * a| ≤ M_V + |lam| + |ψ| * (2 + t1 + t2)
      linarith [abs_nonneg lam]

private lemma semiBanditEstimateVariance_le_of_bound {V : Finset ℝ} {p : ι → ℝ → ℝ} (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (θ_cand B : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) (hB0 : 0 ≤ B)
    (h1_bd : ∀ v_n ∈ V, |semiBanditEstimate ψ (θ n)
      (if θ n < v_n then SlotOutcome.success else SlotOutcome.silence) v_n
      (if θ n < v_n then v_n else 0) (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
      (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n) (otherCondVoI V p θ n) θ_cand| ≤ B)
    (h2_bd : 0 < otherAnyTxProb V p θ n → ∀ v_n ∈ V, ∀ u ∈ V, |semiBanditEstimate ψ (θ n)
      (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success) v_n u
      (aggTxRate V p θ) (nodeTxProb V (p n) (θ n)) (otherAnyTxProb V p θ n)
      (otherSingleSuccessProb V p θ n) (otherCondVoI V p θ n) θ_cand| ≤ B)
    (h3_bd : 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n → ∀ v_n ∈ V,
      |semiBanditEstimate ψ (θ n) SlotOutcome.collision v_n 0 (aggTxRate V p θ)
        (nodeTxProb V (p n) (θ n)) (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
        (otherCondVoI V p θ n) θ_cand| ≤ B) :
    semiBanditEstimateVariance V p ψ θ n θ_cand ≤ B ^ 2 := by
  set α := otherAnyTxProb V p θ n; set β := otherSingleSuccessProb V p θ n
  have hsq : ∀ x : ℝ, |x| ≤ B → x ^ 2 ≤ B ^ 2 := fun x hx ↦ by
    rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB0]; exact hx)
  have h2nd : semiBanditEstimateSecondMoment V p ψ θ n θ_cand ≤ B ^ 2 := by
    rw [semiBanditEstimateSecondMoment]
    have hpt : ∀ v_n ∈ V, oppExpectedMoment (semiBanditEstimate ψ (θ n)) (· ^ 2) V p θ n
        v_n θ_cand ≤ B ^ 2 := fun v_n hvn ↦ by
      unfold oppExpectedMoment; dsimp only
      have hsil0 : 0 ≤ otherSilenceProb V p (thresholdProfile θ) n :=
        otherSilenceProb_nonneg hp_nonneg hp_sum
          (fun m ↦ thresholdStrategy_mem_strategyBox V m (θ m)) n
      have h1 := mul_le_mul_of_nonneg_left (hsq _ (h1_bd v_n hvn)) hsil0
      have h2 :
          (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u *
            (semiBanditEstimate ψ (θ n)
              (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success) v_n u
              (aggTxRate V p θ) (nodeTxProb V (p n) (θ n)) α β
              (otherCondVoI V p θ n) θ_cand) ^ 2) ≤
            (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) * B ^ 2 := by
        by_cases hα : 0 < α
        · rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
            (hsq _ (h2_bd hα v_n hvn u hu)) (oppSingleWeight_nonneg θ n m hu hp_nonneg hp_sum)
        · have hsum0 :
              ∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u = 0 := by
            rw [sum_oppSingleWeight]
            linarith [not_lt.mp hα, (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).1,
              otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum]
          rw [hsum0, zero_mul]
          exact Finset.sum_nonpos fun m hm ↦ Finset.sum_nonpos fun u hu ↦ by
            have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ hu' ↦
              oppSingleWeight_nonneg θ n _ hu' hp_nonneg hp_sum).mp hsum0 m hm
            rw [(Finset.sum_eq_zero_iff_of_nonneg fun _ hu' ↦
              oppSingleWeight_nonneg θ n m hu' hp_nonneg hp_sum).mp hm0 u hu, zero_mul]
      have h3 : (α - β) * (semiBanditEstimate ψ (θ n) SlotOutcome.collision v_n 0
            (aggTxRate V p θ) (nodeTxProb V (p n) (θ n)) α β
            (otherCondVoI V p θ n) θ_cand) ^ 2 ≤ (α - β) * B ^ 2 := by
        by_cases hD : 0 < α - β
        · exact mul_le_mul_of_nonneg_left (hsq _ (h3_bd hD v_n hvn)) hD.le
        · have hDeq : α - β = 0 :=
            le_antisymm (not_lt.mp hD) (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).1
          rw [hDeq, zero_mul, zero_mul]
      linarith [h1, h2, h3, show otherSilenceProb V p (thresholdProfile θ) n * B ^ 2 +
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V, oppSingleWeight V p θ n m u) * B ^ 2 +
        (α - β) * B ^ 2 = B ^ 2 by
          rw [← add_mul, ← add_mul, oppProb_sum_eq_one V p θ n, one_mul]]
    have hsum : ∑ v_n ∈ V, p n v_n * oppExpectedMoment (semiBanditEstimate ψ (θ n)) (· ^ 2)
        V p θ n v_n θ_cand ≤ ∑ v_n ∈ V, p n v_n * B ^ 2 :=
      Finset.sum_le_sum fun v_n hvn ↦ mul_le_mul_of_nonneg_left (hpt v_n hvn) (hp_nonneg n v_n hvn)
    rw [← Finset.sum_mul, hp_sum n, one_mul] at hsum; exact hsum
  rw [semiBanditEstimateVariance_def]
  linarith [sq_nonneg (expectedSemiBanditEstimate V p ψ θ n θ_cand)]

/-- **Theorem 4 (`th:bandit`), part 2b — Explicit finite variance upper bound**: for any
nonempty finite VoI support `V`, the variance of Algorithm 2's semi-bandit estimator is
explicitly bounded in terms of `V.sup'`, `|ψ|`, `|otherCondVoI|`, `aggTxRate`,
`otherAnyTxProb`, and `otherSingleSuccessProb` (with explicit positivity guards on the two
collision-rate denominators). -/
theorem semiBanditEstimateVariance_le {V : Finset ℝ} (hV : V.Nonempty)
    {p : ι → ℝ → ℝ} (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1) :
    semiBanditEstimateVariance V p ψ θ n θ_cand ≤
      (V.sup' hV abs + |otherCondVoI V p θ n| +
        |ψ| * (2 +
          (if 0 < otherAnyTxProb V p θ n then
            aggTxRate V p θ / otherAnyTxProb V p θ n else 0) +
          (if 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n then
            aggTxRate V p θ / (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n)
          else 0))) ^ 2 := by
  set α := otherAnyTxProb V p θ n; set β := otherSingleSuccessProb V p θ n
  set B := V.sup' hV abs + |otherCondVoI V p θ n| +
    |ψ| * (2 + (if 0 < α then aggTxRate V p θ / α else 0) +
      (if 0 < α - β then aggTxRate V p θ / (α - β) else 0))
  have hM0 : 0 ≤ V.sup' hV abs := by
    rcases hV with ⟨v₀, hv₀⟩; exact (abs_nonneg v₀).trans (V.le_sup' abs hv₀)
  have h0_le : |(0 : ℝ)| ≤ V.sup' hV abs := by rw [abs_zero]; exact hM0
  have hR0 : 0 ≤ aggTxRate V p θ :=
    Finset.sum_nonneg fun m _ ↦ nodeTxProb_nonneg (θ m) (hp_nonneg m)
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    refine add_nonneg (add_nonneg hM0 (abs_nonneg _)) (mul_nonneg (abs_nonneg _)
      (add_nonneg (add_nonneg zero_le_two ?_) ?_)) <;>
      (split_ifs with h <;> [exact div_nonneg hR0 h.le; exact le_rfl])
  refine semiBanditEstimateVariance_le_of_bound ψ θ n θ_cand B hp_nonneg hp_sum hB0 ?_ ?_ ?_
  · intro v_n hvn
    exact abs_semiBanditEstimate_le hV ψ θ n θ_cand hp_nonneg hp_sum hvn
      (by split_ifs <;> [exact V.le_sup' abs hvn; exact h0_le]) _ fun h ↦ by split_ifs at h
  · intro hα v_n hvn u hu
    exact abs_semiBanditEstimate_le hV ψ θ n θ_cand hp_nonneg hp_sum hvn
      (V.le_sup' abs hu) _ fun hc ↦ by split_ifs at hc ⊢; exact hα
  · intro hD v_n hvn
    exact abs_semiBanditEstimate_le hV ψ θ n θ_cand hp_nonneg hp_sum hvn h0_le _ fun _ ↦ by
      split_ifs; exacts [by linarith [otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum], hD]

/-- Unguarded variance bound corollary of `semiBanditEstimateVariance_le` when
`0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n` (which automatically implies
`0 < otherAnyTxProb V p θ n`). -/
theorem semiBanditEstimateVariance_le_of_pos {V : Finset ℝ} (hV : V.Nonempty)
    {p : ι → ℝ → ℝ} (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hpos : 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) :
    semiBanditEstimateVariance V p ψ θ n θ_cand ≤
      (V.sup' hV abs + |otherCondVoI V p θ n| +
        |ψ| * (2 + aggTxRate V p θ / otherAnyTxProb V p θ n +
          aggTxRate V p θ /
            (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n))) ^ 2 := by
  have hle := semiBanditEstimateVariance_le hV ψ θ n θ_cand hp_nonneg hp_sum
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd (by
      linarith [otherSingleSuccessProb_nonneg θ n hp_nonneg hp_sum] :
        0 < otherAnyTxProb V p θ n) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)] at hle

/-- Sharp division-free variance bound when `otherAnyTxProb V p θ n =
otherSingleSuccessProb V p θ n` (for instance, in every two-node network): both collision
denominators vanish from the bound because `(ρBar - ρ_n) / α_n = 1` when `0 < α_n` and
multi-opponent collision terms have weight `0`. -/
theorem semiBanditEstimateVariance_le_of_sub_eq_zero {V : Finset ℝ} (hV : V.Nonempty)
    {p : ι → ℝ → ℝ} (ψ : ℝ) (θ : ι → ℝ) (n : ι) (θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hsub : otherAnyTxProb V p θ n = otherSingleSuccessProb V p θ n) :
    semiBanditEstimateVariance V p ψ θ n θ_cand ≤
      (V.sup' hV abs + |otherCondVoI V p θ n| + 2 * |ψ|) ^ 2 := by
  set M_V := V.sup' hV abs; set lam := otherCondVoI V p θ n; set ρBar := aggTxRate V p θ
  set ρn := nodeTxProb V (p n) (θ n); set α := otherAnyTxProb V p θ n
  set β := otherSingleSuccessProb V p θ n; set B := M_V + |lam| + 2 * |ψ|
  have hD0 : α - β = 0 := sub_eq_zero.mpr hsub
  have hE0 : ρBar - ρn - β = 0 := (otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).2.2 hD0
  have hM0 : 0 ≤ M_V := by
    rcases hV with ⟨v₀, hv₀⟩; exact (abs_nonneg v₀).trans (V.le_sup' abs hv₀)
  have hB0 : 0 ≤ B := by linarith [abs_nonneg lam, abs_nonneg ψ]
  refine semiBanditEstimateVariance_le_of_bound ψ θ n θ_cand B hp_nonneg hp_sum hB0 ?_ ?_ ?_
  · intro v_n hvn
    have ha := thresholdStrategy_mem_strategyBox V () θ_cand v_n hvn
    have hle : |thresholdStrategy θ_cand v_n * (v_n - ψ)| ≤ B :=
      ((abs_mul_sub_le ha.1 ha.2).trans (add_le_add (V.le_sup' abs hvn) (le_refl |ψ|))).trans
        (by linarith [abs_nonneg lam, abs_nonneg ψ])
    split_ifs with htx <;> [rw [semiBanditEstimate_success,
      ite_eq_left_iff.mpr fun h ↦ absurd htx h]; rw [semiBanditEstimate_silence]] <;> exact hle
  · intro hα v_n hvn u hu
    have ha := thresholdStrategy_mem_strategyBox V () θ_cand v_n hvn
    split_ifs with htx
    · rw [semiBanditEstimate_collision, ite_eq_left_iff.mpr fun h ↦ absurd htx h, mul_div_assoc,
        show (ρBar - ρn) / α = 1 by rw [show ρBar - ρn = α by linarith, div_self hα.ne'],
        mul_one, show (1 - thresholdStrategy θ_cand v_n) * lam - ψ -
          ψ * thresholdStrategy θ_cand v_n =
          (1 - thresholdStrategy θ_cand v_n) * lam - (1 + thresholdStrategy θ_cand v_n) * ψ
          by ring]
      exact (abs_sub_combo_le ha.1 ha.2).trans (by linarith)
    · rw [semiBanditEstimate_success, ite_eq_right_iff.mpr fun h ↦ absurd h htx]
      exact ((abs_sub_combo_le ha.1 ha.2).trans
        (add_le_add (V.le_sup' abs hu) (le_refl (2 * |ψ|)))).trans
        (by linarith [abs_nonneg lam])
  · intro hD; exact absurd hD0 (ne_of_gt hD)

end PopulationStatisticsAndTheorem4

section ProseErratum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variant of `semiBanditEstimate` implementing the Section V prose formula (`paper.tex:591`),
which divides by `α_n` instead of `α_n - β_n` when node `n` is silent during a collision. -/
noncomputable def proseSemiBanditEstimate (ψ θ_cur : ℝ) (ω : SlotOutcome)
    (v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) : ℝ :=
  let a := thresholdStrategy θ v_n
  match ω with
  | SlotOutcome.silence => a * (v_n - ψ)
  | SlotOutcome.success =>
    if θ_cur < v_n then a * (v_n - ψ) else (1 - a) * v_rx - (1 + a) * ψ
  | SlotOutcome.collision =>
    if θ_cur < v_n then
      (1 - a) * lam_n - ψ * (ρBar - ρ_n) / α_n - ψ * a
    else
      -(ψ * (ρBar - ρ_n - β_n) / α_n) - ψ * a

/-- Definitional equation for `proseSemiBanditEstimate`. -/
theorem proseSemiBanditEstimate_def (ψ θ_cur : ℝ) (ω : SlotOutcome)
    (v_n v_rx ρBar ρ_n α_n β_n lam_n θ : ℝ) :
    proseSemiBanditEstimate ψ θ_cur ω v_n v_rx ρBar ρ_n α_n β_n lam_n θ =
      let a := thresholdStrategy θ v_n
      match ω with
      | SlotOutcome.silence => a * (v_n - ψ)
      | SlotOutcome.success =>
        if θ_cur < v_n then a * (v_n - ψ) else (1 - a) * v_rx - (1 + a) * ψ
      | SlotOutcome.collision =>
        if θ_cur < v_n then
          (1 - a) * lam_n - ψ * (ρBar - ρ_n) / α_n - ψ * a
        else
          -(ψ * (ρBar - ρ_n - β_n) / α_n) - ψ * a := by
  unfold proseSemiBanditEstimate; rfl

/-- Conditional expectation of `proseSemiBanditEstimate` given node `n`'s realized VoI `v_n`. -/
noncomputable def condExpectedProseSemiBanditEstimate (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ) : ℝ :=
  oppExpectedMoment (proseSemiBanditEstimate ψ (θ n)) id V p θ n v_n θ_cand

/-- Definitional equation for `condExpectedProseSemiBanditEstimate`. -/
theorem condExpectedProseSemiBanditEstimate_def (V : Finset ℝ) (p : ι → ℝ → ℝ) (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ) :
    condExpectedProseSemiBanditEstimate V p ψ θ n v_n θ_cand =
      otherSilenceProb V p (thresholdProfile θ) n *
          proseSemiBanditEstimate ψ (θ n)
            (if θ n < v_n then SlotOutcome.success else SlotOutcome.silence)
            v_n (if θ n < v_n then v_n else 0)
            (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
            (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
            (otherCondVoI V p θ n) θ_cand +
        (∑ m ∈ Finset.univ.erase n, ∑ u ∈ V,
          p m u * thresholdStrategy (θ m) u *
            (∏ l ∈ (Finset.univ.erase m).erase n, (1 - nodeTxProb V (p l) (θ l))) *
            proseSemiBanditEstimate ψ (θ n)
              (if θ n < v_n then SlotOutcome.collision else SlotOutcome.success)
              v_n u
              (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
              (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
              (otherCondVoI V p θ n) θ_cand) +
        (otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n) *
          proseSemiBanditEstimate ψ (θ n) SlotOutcome.collision v_n 0
            (aggTxRate V p θ) (nodeTxProb V (p n) (θ n))
            (otherAnyTxProb V p θ n) (otherSingleSuccessProb V p θ n)
            (otherCondVoI V p θ n) θ_cand := by
  unfold condExpectedProseSemiBanditEstimate oppExpectedMoment oppSingleWeight; rfl

/-- Exact conditional bias of the Section V prose equation (`paper.tex:591`) relative to
Algorithm 2 when node `n` is silent (`¬ (θ n < v_n)`) and `α_n - β_n ≠ 0`. -/
theorem condExpectedProseSemiBanditEstimate_sub_eq {V : Finset ℝ} {p : ι → ℝ → ℝ} (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ)
    (hsilent : ¬ θ n < v_n) (hα : otherAnyTxProb V p θ n ≠ 0)
    (hD : otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n ≠ 0) :
    condExpectedProseSemiBanditEstimate V p ψ θ n v_n θ_cand -
      condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand =
        ψ * (aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n) *
          otherSingleSuccessProb V p θ n / otherAnyTxProb V p θ n := by
  rw [condExpectedProseSemiBanditEstimate_def, condExpectedSemiBanditEstimate_def]
  simp only [hsilent, ↓reduceIte, proseSemiBanditEstimate_def, semiBanditEstimate_def]
  set α := otherAnyTxProb V p θ n
  set β := otherSingleSuccessProb V p θ n
  set E := aggTxRate V p θ - nodeTxProb V (p n) (θ n) - β
  have hsub :
      (α - β) * (-(ψ * E / α) - ψ * thresholdStrategy θ_cand v_n) -
        (α - β) * (-(ψ * E / (α - β)) - ψ * thresholdStrategy θ_cand v_n) =
        ψ * E * β / α := by
    field_simp [hα, hD]; ring
  linarith

/-- Whenever `0 < ψ`, `0 < β_n`, `0 < α_n - β_n`, and node `n` is silent (`¬ (θ n < v_n)`),
using `α_n⁻¹` (`paper.tex:591`) instead of `(α_n - β_n)⁻¹` (Algorithm 2) yields a strictly
biased conditional reward estimate. -/
theorem prose_nc_bias_of_silent {V : Finset ℝ} {p : ι → ℝ → ℝ} (ψ : ℝ)
    (θ : ι → ℝ) (n : ι) (v_n θ_cand : ℝ)
    (hp_nonneg : ∀ m, ∀ v ∈ V, 0 ≤ p m v) (hp_sum : ∀ m, ∑ v ∈ V, p m v = 1)
    (hψ : 0 < ψ) (hβ : 0 < otherSingleSuccessProb V p θ n)
    (hD : 0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n)
    (hsilent : ¬ θ n < v_n) :
    condExpectedSemiBanditEstimate V p ψ θ n v_n θ_cand <
      condExpectedProseSemiBanditEstimate V p ψ θ n v_n θ_cand := by
  have hα : 0 < otherAnyTxProb V p θ n := by linarith
  have hE : 0 < aggTxRate V p θ - nodeTxProb V (p n) (θ n) - otherSingleSuccessProb V p θ n := by
    linarith [(otherAnyTxProb_sub_single_bounds θ n hp_nonneg hp_sum).2]
  rw [← sub_pos, condExpectedProseSemiBanditEstimate_sub_eq ψ θ n v_n θ_cand hsilent hα.ne' hD.ne']
  exact div_pos (mul_pos (mul_pos hψ hE) hβ) hα

/-- Concrete 3-node counterexample showing that the Section V prose equation (`paper.tex:591`)
produces a strictly biased estimator both conditionally when node `0` is silent and
unconditionally in expectation over `V = {0, 1}`. -/
theorem exists_prose_nc_bias_mismatch :
    ∃ (V : Finset ℝ) (p : Fin 3 → ℝ → ℝ) (ψ : ℝ) (θ : Fin 3 → ℝ) (n : Fin 3) (θ_cand : ℝ),
      0 < ψ ∧
      (∀ m, ∀ v ∈ V, 0 ≤ p m v) ∧
      (∀ m, ∑ v ∈ V, p m v = 1) ∧
      0 < otherSingleSuccessProb V p θ n ∧
      0 < otherAnyTxProb V p θ n - otherSingleSuccessProb V p θ n ∧
      (∀ v ∈ V, ¬ θ n < v →
        condExpectedSemiBanditEstimate V p ψ θ n v θ_cand <
          condExpectedProseSemiBanditEstimate V p ψ θ n v θ_cand) ∧
      thresholdExpectedReward V p ψ (Function.update θ n θ_cand) <
        ∑ v ∈ V, p n v * condExpectedProseSemiBanditEstimate V p ψ θ n v θ_cand := by
  let V : Finset ℝ := {0, 1}
  let p : Fin 3 → ℝ → ℝ := fun _ v ↦ if v = 1 then (1 / 2 : ℝ) else if v = 0 then (1 / 2 : ℝ) else 0
  have hp_nonneg : ∀ m, ∀ w ∈ V, 0 ≤ p m w := fun _ w _ ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp_sum : ∀ m, ∑ w ∈ V, p m w = 1 := fun _ ↦ by
    norm_num [V, p, Finset.sum_insert, Finset.sum_singleton]
  have hβ : 0 < otherSingleSuccessProb V p (fun _ ↦ 0) 0 := by
    simp [otherSingleSuccessProb_def, nodeTxProb_def, expectedTxProb_def, V, p,
      Fin.sum_univ_three]
    norm_num
  have hD : 0 < otherAnyTxProb V p (fun _ ↦ 0) 0 -
      otherSingleSuccessProb V p (fun _ ↦ 0) 0 := by
    simp [otherAnyTxProb_def, otherSilenceProb_def, otherSingleSuccessProb_def,
      nodeTxProb_def, expectedTxProb_def, thresholdProfile_def, V, p, Fin.sum_univ_three]
    norm_num
  refine ⟨V, p, 1, fun _ ↦ 0, 0, 0, by norm_num, hp_nonneg, hp_sum, hβ, hD, ?_, ?_⟩
  · exact fun v _ hsilent ↦
      prose_nc_bias_of_silent 1 (fun _ ↦ 0) 0 v 0 hp_nonneg hp_sum (by norm_num) hβ hD hsilent
  · rw [← expected_semiBanditEstimate_eq_thresholdExpectedReward 1 (fun _ ↦ 0) 0 0
      hp_nonneg hp_sum, expectedSemiBanditEstimate_def]
    have hlt0 := prose_nc_bias_of_silent 1 (fun _ ↦ 0) 0 0 0 hp_nonneg hp_sum
      (by norm_num) hβ hD (by norm_num)
    have heq1 : condExpectedSemiBanditEstimate V p 1 (fun _ ↦ 0) 0 1 0 =
        condExpectedProseSemiBanditEstimate V p 1 (fun _ ↦ 0) 0 1 0 := by
      rw [condExpectedSemiBanditEstimate_def, condExpectedProseSemiBanditEstimate_def]
      simp [proseSemiBanditEstimate_def, semiBanditEstimate_def]
    simp only [V, Finset.sum_pair (by norm_num : (0 : ℝ) ≠ 1), p, ↓reduceIte, heq1]
    norm_num
    linarith

end ProseErratum

end Papers.arxiv_2508_19141
