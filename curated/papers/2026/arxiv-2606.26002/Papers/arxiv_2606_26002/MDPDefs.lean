module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamar Hibatallah Baghdadi, Kawther Guoual
   Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi, "Hierarchical Reinforcement Learning
   for Neural Network Compression (HiReLC): Pruning and Quantization", arXiv:2606.26002 (v1),
   https://arxiv.org/abs/2606.26002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26002.Defs

/-!
# HiReLC Two-Tier MDP Observation Vectors, Budget Tiers, and Reward Definitions

This module defines the low-level and high-level MDP observation vectors, sensitivity-guided
high-level tier adjustments, and reward components ($R_{\mathrm{acc}}$, $R_{\mathrm{comp}}$,
$R_{\mathrm{budget}}$, $R_{\mathrm{stab}}$, $P_{\mathrm{sens}}$, $r_t^{\mathrm{LLA}}$,
$R_{\mathrm{bal}}$, $R_{\mathrm{sens}}$, $R_{\mathrm{global}}$, $R_{\mathrm{dyn}}$,
$r_t^{\mathrm{HLA}}$, and finite-horizon discounted return) of `arXiv:2606.26002v1`
(*Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and
Quantization*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26002.hlaTierTarget`, `adjustHLATier`, `buildBlockBudget`: high-level
  retained-size tiers, deterministic Fisher-sensitivity tier shifts, and per-block budgets.
* `Papers.arxiv_2606_26002.llaObservation`, `hlaInitialObservation`, `hlaPostObservation`:
  $(12 + K_i)$-dimensional low-level observations and $(5 + 2N)$-dimensional high-level
  observations with dynamic slot reuse.
* `Papers.arxiv_2606_26002.accuracyReward`, `compressionReward`, `budgetReward`,
  `stabilityReward`, `sensitivityPenalty`, `llaReward`: low-level reward components and
  weighted sum.
* `Papers.arxiv_2606_26002.hlaBalanceReward`, `hlaSensitivityReward`, `hlaGlobalReward`,
  `hlaDynamicReward`, `hlaReward`, `discountedReturn`, `rolloutAccuracyReward`: high-level
  reward components, discounted return objective, and surrogate/proxy reward selector.

## Source correspondence

* Section 3.1.3 (`sec:mdp`, `eq:lla_reward`, `eq:psens`, `eq:hla_reward`, `eq:rdyn`,
  `eq:rl_objective`): `main.tex:363-646`.
* Appendix A.1–A.2 (`main.tex:1413-1530`) and Algorithm C (`alg:hirelc`, `main.tex:1692-1721`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26002

/-- High-level compression tier map sending $\ell_i \in \{0, 1, 2, 3, 4\}$ to target
retained-size fractions $\{0.35, 0.30, 0.25, 0.20, 0.15\}$. -/
noncomputable def hlaTierTarget (ℓ : Fin 5) : ℝ :=
  (35 - 5 * (ℓ.val : ℝ)) / 100

@[simp]
theorem hlaTierTarget_apply (ℓ : Fin 5) :
    hlaTierTarget ℓ = (35 - 5 * (ℓ.val : ℝ)) / 100 := by rfl

/-- Sensitivity-guided deterministic tier correction: blocks with $s_i > 0.70$ shift one tier
lighter ($\max(\ell_i - 1, 0)$), and blocks with $s_i < 0.30$ shift one tier more aggressive
($\min(\ell_i + 1, 4)$). -/
noncomputable def adjustHLATier (s : ℝ) (ℓ : Fin 5) : Fin 5 :=
  if 7 / 10 < s then
    ⟨ℓ.val - 1, by omega⟩
  else if s < 3 / 10 then
    ⟨min (ℓ.val + 1) 4, by omega⟩
  else
    ℓ

theorem adjustHLATier_def :
    adjustHLATier = fun s (ℓ : Fin 5) ↦
      if 7 / 10 < s then ⟨ℓ.val - 1, by omega⟩
      else if s < 3 / 10 then ⟨min (ℓ.val + 1) 4, by omega⟩
      else ℓ := by rfl

@[simp]
theorem adjustHLATier_apply (s : ℝ) (ℓ : Fin 5) :
    adjustHLATier s ℓ =
      if 7 / 10 < s then ⟨ℓ.val - 1, by omega⟩
      else if s < 3 / 10 then ⟨min (ℓ.val + 1) 4, by omega⟩
      else ℓ := by rfl

/-- Sensitivity-corrected `BlockBudget` assembled from a high-level compression tier `ℓ`,
Fisher sensitivity score `s`, block bounds `(maxPrune, minBitwidth, allowedDrop)`, and
decoded strategy `strategy`. -/
noncomputable def buildBlockBudget (s : ℝ) (ℓ : Fin 5) (maxPrune : ℝ) (minBitwidth : ℕ)
    (strategy : HLAStrategy) (allowedDrop : ℝ) : BlockBudget where
  targetRetained := hlaTierTarget (adjustHLATier s ℓ)
  maxPrune := maxPrune
  minBitwidth := minBitwidth
  strategy := strategy
  allowedDrop := allowedDrop

@[simp]
theorem buildBlockBudget_targetRetained (s : ℝ) (ℓ : Fin 5) (maxPrune : ℝ)
    (minBitwidth : ℕ) (strategy : HLAStrategy) (allowedDrop : ℝ) :
    (buildBlockBudget s ℓ maxPrune minBitwidth strategy allowedDrop).targetRetained =
      hlaTierTarget (adjustHLATier s ℓ) := by rfl

@[simp]
theorem buildBlockBudget_maxPrune (s : ℝ) (ℓ : Fin 5) (maxPrune : ℝ)
    (minBitwidth : ℕ) (strategy : HLAStrategy) (allowedDrop : ℝ) :
    (buildBlockBudget s ℓ maxPrune minBitwidth strategy allowedDrop).maxPrune =
      maxPrune := by rfl

@[simp]
theorem buildBlockBudget_minBitwidth (s : ℝ) (ℓ : Fin 5) (maxPrune : ℝ)
    (minBitwidth : ℕ) (strategy : HLAStrategy) (allowedDrop : ℝ) :
    (buildBlockBudget s ℓ maxPrune minBitwidth strategy allowedDrop).minBitwidth =
      minBitwidth := by rfl

/-- Low-level observation vector of dimension $12 + K_i$ for block $B_i$, reading block budget
fields $(R_i, p_i, \Delta_{\mathrm{acc},i})$ directly from `budget`. -/
noncomputable def llaObservation {numKernels : ℕ} (normBlockIdx sens nuBar dropEst : ℝ)
    (budget : BlockBudget) (surrReady : Bool) (stepReward : ℝ)
    (occupancy : Fin numKernels → ℝ) (idx : Fin (12 + numKernels)) : ℝ :=
  if h : idx.val < 12 then
    match idx.val with
    | 0 => normBlockIdx
    | 1 => sens
    | 2 => nuBar
    | 3 => nuBar - budget.targetRetained
    | 4 => dropEst / 10
    | 5 => 1
    | 6 => budget.targetRetained
    | 7 => budget.strategy.code
    | 8 => budget.allowedDrop / 10
    | 9 => 1
    | 10 => if surrReady then 1 else 0
    | _ => stepReward / 100
  else
    occupancy ⟨idx.val - 12, by omega⟩

@[simp]
theorem llaObservation_apply {numKernels : ℕ} (normBlockIdx sens nuBar dropEst : ℝ)
    (budget : BlockBudget) (surrReady : Bool) (stepReward : ℝ)
    (occupancy : Fin numKernels → ℝ) (idx : Fin (12 + numKernels)) :
    llaObservation normBlockIdx sens nuBar dropEst budget surrReady stepReward
      occupancy idx =
      if h : idx.val < 12 then
        match idx.val with
        | 0 => normBlockIdx
        | 1 => sens
        | 2 => nuBar
        | 3 => nuBar - budget.targetRetained
        | 4 => dropEst / 10
        | 5 => 1
        | 6 => budget.targetRetained
        | 7 => budget.strategy.code
        | 8 => budget.allowedDrop / 10
        | 9 => 1
        | 10 => if surrReady then 1 else 0
        | _ => stepReward / 100
      else
        occupancy ⟨idx.val - 12, by omega⟩ := by rfl

/-- High-level pre-action observation vector of dimension $5 + 2N$ encoding previous-cycle
feedback, cycle progress, global constraints, and interleaved $(s_i, R_i)$ descriptors. -/
noncomputable def hlaInitialObservation {N : ℕ} (prevDrop prevNu cycleProg nuStar maxDrop : ℝ)
    (sens targetR : Fin N → ℝ) (idx : Fin (5 + 2 * N)) : ℝ :=
  if h : idx.val < 5 then
    match idx.val with
    | 0 => prevDrop / 10
    | 1 => prevNu
    | 2 => cycleProg
    | 3 => nuStar
    | _ => maxDrop / 10
  else
    let offset := idx.val - 5
    let blk : Fin N := ⟨offset / 2, by omega⟩
    if offset % 2 = 0 then sens blk else targetR blk

@[simp]
theorem hlaInitialObservation_apply {N : ℕ} (prevDrop prevNu cycleProg nuStar maxDrop : ℝ)
    (sens targetR : Fin N → ℝ) (idx : Fin (5 + 2 * N)) :
    hlaInitialObservation prevDrop prevNu cycleProg nuStar maxDrop sens targetR idx =
      if h : idx.val < 5 then
        match idx.val with
        | 0 => prevDrop / 10
        | 1 => prevNu
        | 2 => cycleProg
        | 3 => nuStar
        | _ => maxDrop / 10
      else
        let offset := idx.val - 5
        let blk : Fin N := ⟨offset / 2, by omega⟩
        if offset % 2 = 0 then sens blk else targetR blk := by rfl

/-- High-level post-transition observation vector of dimension $5 + 2N$ reusing slots $3$ and
$4$ for the global compression gap $|\bar{\nu} - \bar{\nu}^*|$ and normalized immediate
reward. -/
noncomputable def hlaPostObservation {N : ℕ} (prevDrop prevNu cycleProg nuRealized nuStar
    normImmReward : ℝ) (sens targetR : Fin N → ℝ) (idx : Fin (5 + 2 * N)) : ℝ :=
  if h : idx.val < 5 then
    match idx.val with
    | 0 => prevDrop / 10
    | 1 => prevNu
    | 2 => cycleProg
    | 3 => |nuRealized - nuStar|
    | _ => normImmReward
  else
    let offset := idx.val - 5
    let blk : Fin N := ⟨offset / 2, by omega⟩
    if offset % 2 = 0 then sens blk else targetR blk

@[simp]
theorem hlaPostObservation_apply {N : ℕ} (prevDrop prevNu cycleProg nuRealized nuStar
    normImmReward : ℝ) (sens targetR : Fin N → ℝ) (idx : Fin (5 + 2 * N)) :
    hlaPostObservation prevDrop prevNu cycleProg nuRealized nuStar normImmReward sens
      targetR idx =
      if h : idx.val < 5 then
        match idx.val with
        | 0 => prevDrop / 10
        | 1 => prevNu
        | 2 => cycleProg
        | 3 => |nuRealized - nuStar|
        | _ => normImmReward
      else
        let offset := idx.val - 5
        let blk : Fin N := ⟨offset / 2, by omega⟩
        if offset % 2 = 0 then sens blk else targetR blk := by rfl

/-- Piecewise-linear low-level accuracy-retention reward $R_{\mathrm{acc}}(\Delta\hat{\mathcal{A}})$
with breakpoints at $1$, $2$, and $3$ percentage points and floor at $0$. -/
noncomputable def accuracyReward (dropEst : ℝ) : ℝ :=
  if dropEst < 1 then 100
  else if dropEst < 2 then 95 - 5 * (dropEst - 1)
  else if dropEst < 3 then 85 - 10 * (dropEst - 2)
  else max 0 (70 - 10 * (dropEst - 3))

theorem accuracyReward_def :
    accuracyReward = fun dropEst ↦
      if dropEst < 1 then 100
      else if dropEst < 2 then 95 - 5 * (dropEst - 1)
      else if dropEst < 3 then 85 - 10 * (dropEst - 2)
      else max 0 (70 - 10 * (dropEst - 3)) := by rfl

@[simp]
theorem accuracyReward_apply (dropEst : ℝ) :
    accuracyReward dropEst =
      if dropEst < 1 then 100
      else if dropEst < 2 then 95 - 5 * (dropEst - 1)
      else if dropEst < 3 then 85 - 10 * (dropEst - 2)
      else max 0 (70 - 10 * (dropEst - 3)) := by rfl

/-- Low-level storage-compression reward $R_{\mathrm{comp}}(\bar{\nu}_i) = 60(1 - \bar{\nu}_i)$. -/
def compressionReward (νBar : ℝ) : ℝ :=
  60 * (1 - νBar)

theorem compressionReward_def : compressionReward = fun νBar ↦ 60 * (1 - νBar) := by rfl

@[simp]
theorem compressionReward_apply (νBar : ℝ) : compressionReward νBar = 60 * (1 - νBar) := by rfl

/-- Exponential budget-compliance reward
$R_{\mathrm{budget}}(\bar{\nu}_i, R_i) = 20 \exp(-10 |\bar{\nu}_i - R_i|)$. -/
noncomputable def budgetReward (νBar targetR : ℝ) : ℝ :=
  20 * Real.exp (-10 * |νBar - targetR|)

theorem budgetReward_def :
    budgetReward = fun νBar targetR ↦ 20 * Real.exp (-10 * |νBar - targetR|) := by rfl

@[simp]
theorem budgetReward_apply (νBar targetR : ℝ) :
    budgetReward νBar targetR = 20 * Real.exp (-10 * |νBar - targetR|) := by rfl

/-- Empirical arithmetic mean of a finite real sequence, returning $0$ on the empty list. -/
noncomputable def windowMean (H : List ℝ) : ℝ :=
  H.sum / (H.length : ℝ)

theorem windowMean_def : windowMean = fun H ↦ H.sum / (H.length : ℝ) := by rfl

@[simp]
theorem windowMean_apply (H : List ℝ) : windowMean H = H.sum / (H.length : ℝ) := by rfl

/-- Population variance of a finite real window around `windowMean H`, equal to $0$ when empty. -/
noncomputable def windowVariance (H : List ℝ) : ℝ :=
  match H with
  | [] => 0
  | _ => ((H.map fun x ↦ (x - windowMean H) ^ 2).sum) / (H.length : ℝ)

@[simp]
theorem windowVariance_nil : windowVariance [] = 0 := by rfl

@[simp]
theorem windowVariance_cons (r : ℝ) (rs : List ℝ) :
    windowVariance (r :: rs) =
      (((r :: rs).map fun x ↦ (x - windowMean (r :: rs)) ^ 2).sum) /
        ((r :: rs).length : ℝ) := by rfl

/-- Population standard deviation $\mathrm{std}(H) = \sqrt{\mathrm{Var}(H)}$ of a finite reward
window, equal to $0$ when empty. -/
noncomputable def windowStdDev (H : List ℝ) : ℝ :=
  Real.sqrt (windowVariance H)

theorem windowStdDev_def : windowStdDev = fun H ↦ Real.sqrt (windowVariance H) := by rfl

@[simp]
theorem windowStdDev_apply (H : List ℝ) :
    windowStdDev H = Real.sqrt (windowVariance H) := by rfl

/-- Low-level reward-stability regularizer $R_{\mathrm{stab}}(H) = -2 \cdot \mathrm{std}(H)$. -/
noncomputable def stabilityReward (H : List ℝ) : ℝ :=
  -2 * windowStdDev H

theorem stabilityReward_def : stabilityReward = fun H ↦ -2 * windowStdDev H := by rfl

@[simp]
theorem stabilityReward_apply (H : List ℝ) :
    stabilityReward H = -2 * windowStdDev H := by rfl

/-- Fisher-guided block sensitivity penalty
$P_{\mathrm{sens}}(s_i, \bar{\nu}_i) = 12 \cdot s_i \cdot (1 - \bar{\nu}_i)$. -/
def sensitivityPenalty (s νBar : ℝ) : ℝ :=
  12 * s * (1 - νBar)

theorem sensitivityPenalty_def :
    sensitivityPenalty = fun s νBar ↦ 12 * s * (1 - νBar) := by rfl

@[simp]
theorem sensitivityPenalty_apply (s νBar : ℝ) :
    sensitivityPenalty s νBar = 12 * s * (1 - νBar) := by rfl

/-- Total low-level agent step reward
$r_t^{\mathrm{LLA}} = \alpha_j R_{\mathrm{acc}} + \beta_j R_{\mathrm{comp}} + R_{\mathrm{budget}}
+ \gamma_j R_{\mathrm{stab}} - P_{\mathrm{sens}}$. -/
noncomputable def llaReward (α β γ dropEst νBar targetR s : ℝ) (H : List ℝ) : ℝ :=
  α * accuracyReward dropEst + β * compressionReward νBar +
    budgetReward νBar targetR + γ * stabilityReward H - sensitivityPenalty s νBar

theorem llaReward_def :
    llaReward = fun α β γ dropEst νBar targetR s H ↦
      α * accuracyReward dropEst + β * compressionReward νBar +
        budgetReward νBar targetR + γ * stabilityReward H - sensitivityPenalty s νBar := by rfl

@[simp]
theorem llaReward_apply (α β γ dropEst νBar targetR s : ℝ) (H : List ℝ) :
    llaReward α β γ dropEst νBar targetR s H =
      α * accuracyReward dropEst + β * compressionReward νBar +
        budgetReward νBar targetR + γ * stabilityReward H - sensitivityPenalty s νBar := by rfl

/-- High-level unweighted variance penalty $R_{\mathrm{bal}} = -10 \cdot \mathrm{Var}(\{R_i\})$. -/
noncomputable def hlaBalanceReward {N : ℕ} (R : Fin N → ℝ) : ℝ :=
  -10 * windowVariance (List.ofFn R)

@[simp]
theorem hlaBalanceReward_apply {N : ℕ} (R : Fin N → ℝ) :
    hlaBalanceReward R = -10 * windowVariance (List.ofFn R) := by rfl

/-- Per-block sensitivity-alignment bonus rewarding conservative budgets ($R_i > 0.3$) on
high-sensitivity blocks ($s_i > 0.7$) and aggressive budgets ($R_i < 0.2$) on low-sensitivity
blocks ($s_i < 0.3$). -/
noncomputable def hlaSensitivityBlockTerm (s R : ℝ) : ℝ :=
  (if 7 / 10 < s ∧ 3 / 10 < R then 10 * (R - 3 / 10) else 0) +
    (if s < 3 / 10 ∧ R < 2 / 10 then 5 * (2 / 10 - R) else 0)

theorem hlaSensitivityBlockTerm_def :
    hlaSensitivityBlockTerm = fun s R ↦
      (if 7 / 10 < s ∧ 3 / 10 < R then 10 * (R - 3 / 10) else 0) +
        (if s < 3 / 10 ∧ R < 2 / 10 then 5 * (2 / 10 - R) else 0) := by rfl

@[simp]
theorem hlaSensitivityBlockTerm_apply (s R : ℝ) :
    hlaSensitivityBlockTerm s R =
      (if 7 / 10 < s ∧ 3 / 10 < R then 10 * (R - 3 / 10) else 0) +
        (if s < 3 / 10 ∧ R < 2 / 10 then 5 * (2 / 10 - R) else 0) := by rfl

/-- Total high-level sensitivity-alignment reward $R_{\mathrm{sens}}$ summed across blocks. -/
noncomputable def hlaSensitivityReward {N : ℕ} (s R : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, hlaSensitivityBlockTerm (s i) (R i)

@[simp]
theorem hlaSensitivityReward_apply {N : ℕ} (s R : Fin N → ℝ) :
    hlaSensitivityReward s R = ∑ i : Fin N, hlaSensitivityBlockTerm (s i) (R i) := by rfl

/-- High-level global target-adherence term
$R_{\mathrm{global}}(\bar{R}, \bar{\nu}^*) = -50 \cdot |\bar{R} - \bar{\nu}^*|$. -/
def hlaGlobalReward (rBar nuStar : ℝ) : ℝ :=
  -50 * |rBar - nuStar|

@[simp]
theorem hlaGlobalReward_apply (rBar nuStar : ℝ) :
    hlaGlobalReward rBar nuStar = -50 * |rBar - nuStar| := by rfl

/-- High-level cycle-feedback correction term $R_{\mathrm{dyn}}$ comparing previous-cycle
accuracy drop $\Delta\mathcal{A}^{(t-1)}$ and retained-size fraction $\bar{\nu}^{(t-1)}$
against the proposed mean target $\bar{R}$. -/
noncomputable def hlaDynamicReward (prevDrop maxDrop prevNu nuStar rBar : ℝ) : ℝ :=
  if maxDrop < prevDrop ∧ rBar < prevNu then -50 * (prevDrop - maxDrop)
  else if maxDrop < prevDrop ∧ prevNu ≤ rBar then 20
  else if nuStar < prevNu ∧ rBar < prevNu then 20
  else 0

theorem hlaDynamicReward_def :
    hlaDynamicReward = fun prevDrop maxDrop prevNu nuStar rBar ↦
      if maxDrop < prevDrop ∧ rBar < prevNu then -50 * (prevDrop - maxDrop)
      else if maxDrop < prevDrop ∧ prevNu ≤ rBar then 20
      else if nuStar < prevNu ∧ rBar < prevNu then 20
      else 0 := by rfl

@[simp]
theorem hlaDynamicReward_apply (prevDrop maxDrop prevNu nuStar rBar : ℝ) :
    hlaDynamicReward prevDrop maxDrop prevNu nuStar rBar =
      if maxDrop < prevDrop ∧ rBar < prevNu then -50 * (prevDrop - maxDrop)
      else if maxDrop < prevDrop ∧ prevNu ≤ rBar then 20
      else if nuStar < prevNu ∧ rBar < prevNu then 20
      else 0 := by rfl

/-- Total high-level agent step reward
$r_t^{\mathrm{HLA}} = R_{\mathrm{bal}} + R_{\mathrm{sens}} + R_{\mathrm{global}} +
R_{\mathrm{dyn}}$. -/
noncomputable def hlaReward {N : ℕ} (s R : Fin N → ℝ)
    (prevDrop maxDrop prevNu nuStar rBar : ℝ) : ℝ :=
  hlaBalanceReward R + hlaSensitivityReward s R + hlaGlobalReward rBar nuStar +
    hlaDynamicReward prevDrop maxDrop prevNu nuStar rBar

@[simp]
theorem hlaReward_apply {N : ℕ} (s R : Fin N → ℝ)
    (prevDrop maxDrop prevNu nuStar rBar : ℝ) :
    hlaReward s R prevDrop maxDrop prevNu nuStar rBar =
      hlaBalanceReward R + hlaSensitivityReward s R + hlaGlobalReward rBar nuStar +
        hlaDynamicReward prevDrop maxDrop prevNu nuStar rBar := by rfl

/-- Finite-horizon discounted return $\sum_{t=0}^T \gamma_{\mathrm{RL}}^t r_t^\ell$ selecting the
low-level or high-level reward stream according to `tier`. -/
def discountedReturn {T : ℕ} (γRL : ℝ) (tier : AgentTier)
    (rLLA rHLA : Fin (T + 1) → ℝ) : ℝ :=
  ∑ t : Fin (T + 1), γRL ^ t.val *
    match tier with
    | .lla => rLLA t
    | .hla => rHLA t

@[simp]
theorem discountedReturn_lla {T : ℕ} (γRL : ℝ) (rLLA rHLA : Fin (T + 1) → ℝ) :
    discountedReturn γRL .lla rLLA rHLA = ∑ t : Fin (T + 1), γRL ^ t.val * rLLA t := by rfl

@[simp]
theorem discountedReturn_hla {T : ℕ} (γRL : ℝ) (rLLA rHLA : Fin (T + 1) → ℝ) :
    discountedReturn γRL .hla rLLA rHLA = ∑ t : Fin (T + 1), γRL ^ t.val * rHLA t := by rfl

/-- Arithmetic-mean aggregation $n_h^{-1} \sum_{h=1}^{n_h} x_h$ of numerical block-budget
proposals across a high-level agent ensemble. -/
noncomputable def hlaMeanNumerical {nHLA : ℕ} (proposals : Fin nHLA → ℝ) : ℝ :=
  (∑ h : Fin nHLA, proposals h) / (nHLA : ℝ)

@[simp]
theorem hlaMeanNumerical_apply {nHLA : ℕ} (proposals : Fin nHLA → ℝ) :
    hlaMeanNumerical proposals = (∑ h : Fin nHLA, proposals h) / (nHLA : ℝ) := by rfl

/-- Vote count $|\{h : \sigma_h = \sigma\}|$ of a strategy proposal across `nHLA` high-level
agents. -/
def hlaVoteCount {nHLA : ℕ} (proposals : Fin nHLA → HLAStrategy) (σ : HLAStrategy) : ℕ :=
  (Finset.univ.filter fun h : Fin nHLA ↦ proposals h = σ).card

@[simp]
theorem hlaVoteCount_apply {nHLA : ℕ} (proposals : Fin nHLA → HLAStrategy)
    (σ : HLAStrategy) :
    hlaVoteCount proposals σ =
      (Finset.univ.filter fun h : Fin nHLA ↦ proposals h = σ).card := by rfl

/-- Majority-vote mode strategy $\mathrm{mode}(\{\sigma_h\}_{h=1}^{n_h})$ maximizing
`hlaVoteCount` across the three `HLAStrategy` choices. -/
def hlaModeStrategy {nHLA : ℕ} (proposals : Fin nHLA → HLAStrategy) : HLAStrategy :=
  let cq := hlaVoteCount proposals .quantization
  let cp := hlaVoteCount proposals .pruning
  let ca := hlaVoteCount proposals .auto
  if cp ≤ cq ∧ ca ≤ cq then .quantization
  else if ca ≤ cp then .pruning
  else .auto

/-- The selected `hlaModeStrategy` has vote count at least that of every strategy option. -/
theorem hlaVoteCount_le_mode {nHLA : ℕ} (proposals : Fin nHLA → HLAStrategy)
    (σ : HLAStrategy) :
    hlaVoteCount proposals σ ≤ hlaVoteCount proposals (hlaModeStrategy proposals) := by
  dsimp [hlaModeStrategy]
  cases σ <;> split_ifs <;> omega

/-- Surrogate-versus-proxy accuracy-retention reward selector used during low-level policy
rollouts: uses $\mathcal{A}_{\mathrm{base}} - \hat{f}(\mathbf{c})$ once the replay buffer reaches
$N_{\mathrm{rep}}^{\min}$, and $\mathrm{MSE}_{\mathrm{logit}}$ during cold-start. -/
noncomputable def rolloutAccuracyReward (bufSize minBuf : ℕ)
    (baseAcc surrPred mseLogit : ℝ) : ℝ :=
  if minBuf ≤ bufSize then
    accuracyReward (baseAcc - surrPred)
  else
    accuracyReward mseLogit

@[simp]
theorem rolloutAccuracyReward_of_ge {bufSize minBuf : ℕ} (h : minBuf ≤ bufSize)
    (baseAcc surrPred mseLogit : ℝ) :
    rolloutAccuracyReward bufSize minBuf baseAcc surrPred mseLogit =
      accuracyReward (baseAcc - surrPred) := by
  simp [rolloutAccuracyReward, h]

@[simp]
theorem rolloutAccuracyReward_of_lt {bufSize minBuf : ℕ} (h : bufSize < minBuf)
    (baseAcc surrPred mseLogit : ℝ) :
    rolloutAccuracyReward bufSize minBuf baseAcc surrPred mseLogit =
      accuracyReward mseLogit := by
  have hnot : ¬ minBuf ≤ bufSize := not_le.mpr h
  simp [rolloutAccuracyReward, hnot]

end Papers.arxiv_2606_26002
