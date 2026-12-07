module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Balinsky, A. D. Balinsky, "Enhancing
   Conformal Prediction Using E-Test Statistics", arXiv:2403.19082 (v1),
   https://arxiv.org/abs/2403.19082v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_19082.ETestConformal
public import TauCeti.Probability.Exchangeability.Map

/-!
# Non-Conformity Measures, Inductive Conformal Prediction, and Monotone Transformations

This module formalizes Section 3 (*Experiments and Results*) of A. A. Balinsky and A. D. Balinsky,
*Enhancing Conformal Prediction Using E-Test Statistics* (`arXiv:2403.19082v1`):

1. **Equivariant non-conformity measures and leave-one-out characterization** (lines 161–175):
   `NonconformityMeasure Z` (sequence of $S_{n+1}$-equivariant maps
   $A^{(n+1)} : Z^{n+1} \to \mathbb{R}^{n+1}$), `LeaveOneOutFamily Z` (scalar score maps
   $A_{n+1} : Z^{n+1} \to \mathbb{R}$ invariant under permutations of the last $n$ arguments),
   and their exact bijection (`NonconformityMeasure.ofLeaveOneOut`,
   `NonconformityMeasure.toLeaveOneOut`, `nonconformityMeasureEquivLeaveOneOut`).
2. **Exchangeability of non-conformity scores and inductive loss conformal prediction**
   (lines 180–255):
   `NonconformityMeasure.scoreProcess`, `NonconformityMeasure.exchangeableAt_scoreProcess`,
   `NonconformityMeasure.isSymmetricTupleLaw_scores`, the inductive loss-function non-conformity
   measure `NonconformityMeasure.ofLoss` ($\alpha_i = \mathrm{LossFunction}(z_i)$, line 183),
   inductive conformal prediction regions (`bbPredictionSet`, `pValuePredictionSet`) with
   finite-sample coverage guarantees $\ge 1 - \alpha$ and $\ge 1 - \epsilon$, and verification of
   the Section 3.1 and 3.2 calibration parameters ($\alpha = 0.05$, $n = 5000$).
3. **Monotone transformation rank invariance vs. e-test sensitivity** (lines 257–258):
   `conformalRankCount_comp_strictMono` and `conformalPValue_comp_strictMono` showing that applying
   any strictly increasing transformation $\phi : \mathbb{R} \to \mathbb{R}$ to exchangeable random
   variables preserves exchangeability and leaves rank-based p-value statistics pointwise unchanged,
   paired with `exists_strictMono_eStatistic_ne` showing that a strictly increasing transformation
   alters the mean and the e-test statistic $F$.
4. **Joint intended-domain non-vacuity**:
   `joint_nonvacuity_etest_conformal` verifying that all hypotheses of Lemma 1, Theorem 1,
   Corollary 1.1, the BB-predictor, and the non-conformity score coverage theorems are jointly
   satisfied on a concrete non-degenerate probability space with non-constant positive exchangeable
   losses.

## Main declarations

* `Papers.arxiv_2403_19082.NonconformityMeasure`
* `Papers.arxiv_2403_19082.LeaveOneOutFamily`
* `Papers.arxiv_2403_19082.nonconformityMeasureEquivLeaveOneOut`
* `Papers.arxiv_2403_19082.NonconformityMeasure.ofLoss`
* `Papers.arxiv_2403_19082.NonconformityMeasure.scoreProcess`
* `Papers.arxiv_2403_19082.NonconformityMeasure.exchangeableAt_scoreProcess`
* `Papers.arxiv_2403_19082.NonconformityMeasure.measure_conformalPValue_gt_ge`
* `Papers.arxiv_2403_19082.NonconformityMeasure.theorem_main_result`
* `Papers.arxiv_2403_19082.NonconformityMeasure.measure_ge_bbMultiplier_mul_calibrationMean_le`
* `Papers.arxiv_2403_19082.bbPredictionSet`, `Papers.arxiv_2403_19082.pValuePredictionSet`
* `Papers.arxiv_2403_19082.measure_mem_bbPredictionSet_ge`
* `Papers.arxiv_2403_19082.measure_mem_pValuePredictionSet_ge`
* `Papers.arxiv_2403_19082.conformalRankCount_comp_strictMono`
* `Papers.arxiv_2403_19082.conformalPValue_comp_strictMono`
* `Papers.arxiv_2403_19082.exists_strictMono_eStatistic_ne`
* `Papers.arxiv_2403_19082.joint_nonvacuity_etest_conformal`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_19082

open MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib.ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Ω Z X Y : Type*}

/-! ### 1. Non-Conformity Measures and Leave-One-Out Representation -/

section NonconformityDef

/-- **Definition** (Section 3, lines 161–164):
Let $Z$ be a set of possible observations. A **non-conformity measure** $A$ is a sequence of
permutation-equivariant maps $A^{(n+1)} : Z^{n+1} \to \mathbb{R}^{n+1}$ for
$n = 0, 1, 2, \ldots$. -/
@[ext]
structure NonconformityMeasure (Z : Type*) where
  /-- The $(n + 1)$-sample non-conformity score map
  $A^{(n+1)} : (\mathrm{Fin}(n + 1) \to Z) \to (\mathrm{Fin}(n + 1) \to \mathbb{R})$. -/
  scoreMap : ∀ n : ℕ, (Fin (n + 1) → Z) → (Fin (n + 1) → ℝ)
  /-- Equivariance under every coordinate permutation $\sigma \in S_{n+1}$:
  $A^{(n+1)}(z \circ \sigma)_i = A^{(n+1)}(z)_{\sigma(i)}$. -/
  equivariant : ∀ (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → Z),
    scoreMap n (fun i => z (σ i)) = fun i => scoreMap n z (σ i)

@[simp]
theorem NonconformityMeasure.scoreMap_comp_perm (A : NonconformityMeasure Z) (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → Z) (i : Fin (n + 1)) :
    A.scoreMap n (fun j => z (σ j)) i = A.scoreMap n z (σ i) :=
  congrFun (A.equivariant n σ z) i

/-- Leave-one-out representation of a non-conformity measure (Section 3, lines 170–175):
a sequence of scalar functions $A_{n+1} : Z^{n+1} \to \mathbb{R}$ that are invariant under all
permutations of the last $n$ arguments (i.e. permutations $\tau \in S_{n+1}$ fixing coordinate
`0 : Fin (n + 1)`), so that
$$\alpha_i = A_{n+1}(z_i; z_1, \ldots, z_{i-1}, z_{i+1}, \ldots, z_{n+1}).$$ -/
@[ext]
structure LeaveOneOutFamily (Z : Type*) where
  /-- Scalar score functional $A_{n+1} : (\mathrm{Fin}(n + 1) \to Z) \to \mathbb{R}$ treating
  slot `0` as the target observation and slots `1, …, n` as the bag of remaining observations. -/
  eval : ∀ n : ℕ, (Fin (n + 1) → Z) → ℝ
  /-- Invariance under any permutation $\tau \in S_{n+1}$ fixing coordinate `0`. -/
  invariant_of_fix_zero : ∀ (n : ℕ) (τ : Equiv.Perm (Fin (n + 1))),
    τ 0 = 0 → ∀ z : Fin (n + 1) → Z, eval n (fun j => z (τ j)) = eval n z

/-- Constructing an equivariant `NonconformityMeasure Z` from a `LeaveOneOutFamily Z` by placing the
$i$-th observation in slot `0` via `Equiv.swap 0 i` (Section 3, lines 170–175). -/
def NonconformityMeasure.ofLeaveOneOut (F : LeaveOneOutFamily Z) : NonconformityMeasure Z where
  scoreMap n z i := F.eval n (fun j => z (Equiv.swap (0 : Fin (n + 1)) i j))
  equivariant n σ z := by
    funext i
    let τ : Equiv.Perm (Fin (n + 1)) :=
      (Equiv.swap (0 : Fin (n + 1)) i).trans (σ.trans (Equiv.swap (0 : Fin (n + 1)) (σ i)))
    have hτ0 : τ 0 = 0 := by
      simp [τ]
    have hcomp :
        (fun j : Fin (n + 1) => z (σ (Equiv.swap (0 : Fin (n + 1)) i j))) =
          fun j : Fin (n + 1) =>
            (fun k => z (Equiv.swap (0 : Fin (n + 1)) (σ i) k)) (τ j) := by
      funext j
      simp [τ]
    rw [hcomp]
    exact F.invariant_of_fix_zero n τ hτ0 (fun k => z (Equiv.swap (0 : Fin (n + 1)) (σ i) k))

/-- Extracting the `LeaveOneOutFamily Z` from an equivariant `NonconformityMeasure Z` by reading off
the score at coordinate `0 : Fin (n + 1)`. -/
def NonconformityMeasure.toLeaveOneOut (A : NonconformityMeasure Z) : LeaveOneOutFamily Z where
  eval n z := A.scoreMap n z 0
  invariant_of_fix_zero n τ hτ0 z := by
    rw [A.scoreMap_comp_perm n τ z 0, hτ0]

/-- Equivalence between $S_{n+1}$-equivariant vector maps $A^{(n+1)} : Z^{n+1} \to \mathbb{R}^{n+1}$
and scalar score maps $A_{n+1} : Z^{n+1} \to \mathbb{R}$ invariant under permutations of the last
$n$ variables (Section 3, lines 161–175). -/
def nonconformityMeasureEquivLeaveOneOut : NonconformityMeasure Z ≃ LeaveOneOutFamily Z where
  toFun := NonconformityMeasure.toLeaveOneOut
  invFun := NonconformityMeasure.ofLeaveOneOut
  left_inv A := by
    ext n z i
    simp [NonconformityMeasure.ofLeaveOneOut, NonconformityMeasure.toLeaveOneOut]
  right_inv F := by
    ext n z
    simp [NonconformityMeasure.ofLeaveOneOut, NonconformityMeasure.toLeaveOneOut]

/-- The simplest inductive non-conformity measure where $A_{n+1}$ depends solely on the individual
observation via a loss function $\alpha_i = \mathrm{LossFunction}(z_i)$ (Section 3, line 183). -/
def NonconformityMeasure.ofLoss (loss : Z → ℝ) : NonconformityMeasure Z where
  scoreMap _ z i := loss (z i)
  equivariant _ _ _ := rfl

@[simp]
theorem NonconformityMeasure.ofLoss_scoreMap (loss : Z → ℝ) (n : ℕ) (z : Fin (n + 1) → Z)
    (i : Fin (n + 1)) :
    (NonconformityMeasure.ofLoss loss).scoreMap n z i = loss (z i) :=
  rfl

end NonconformityDef

/-! ### 2. Exchangeability of Non-Conformity Scores (Section 3, lines 180–184) -/

section ScoreExchangeability

/-- Given a non-conformity measure $A$, a horizon $n$, and an observation sequence
`Z_obs : ℕ → Ω → Z`, `A.scoreProcess Z_obs n` is the sequence of non-conformity scores
$\alpha_1(\omega), \ldots, \alpha_{n+1}(\omega)$ on the first $n + 1$ coordinates (extended by $0$
past index $n$). -/
def NonconformityMeasure.scoreProcess (A : NonconformityMeasure Z) (Z_obs : ℕ → Ω → Z)
    (n : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if hk : k < n + 1 then A.scoreMap n (prefixTuple Z_obs n ω) ⟨k, hk⟩ else 0

@[simp]
theorem NonconformityMeasure.scoreProcess_coe (A : NonconformityMeasure Z) (Z_obs : ℕ → Ω → Z)
    (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    A.scoreProcess Z_obs n i.val ω = A.scoreMap n (prefixTuple Z_obs n ω) i := by
  simp [NonconformityMeasure.scoreProcess, i.isLt]

@[simp]
theorem NonconformityMeasure.prefixTuple_scoreProcess (A : NonconformityMeasure Z)
    (Z_obs : ℕ → Ω → Z) (n : ℕ) (ω : Ω) :
    prefixTuple (A.scoreProcess Z_obs n) n ω = A.scoreMap n (prefixTuple Z_obs n ω) := by
  funext i
  exact A.scoreProcess_coe Z_obs n i ω

theorem NonconformityMeasure.ofLoss_scoreProcess_coe (loss : Z → ℝ) (Z_obs : ℕ → Ω → Z)
    (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    (NonconformityMeasure.ofLoss loss).scoreProcess Z_obs n i.val ω = loss (Z_obs i.val ω) := by
  simp

variable [MeasurableSpace Ω] [MeasurableSpace Z]

/-- Pushing a permutation-invariant probability measure on $Z^{n+1}$ forward through a measurable
equivariant non-conformity measure $A^{(n+1)}$ yields a permutation-invariant probability measure on
$\mathbb{R}^{n+1}$ (Section 3, line 181). -/
theorem NonconformityMeasure.isSymmetricTupleLaw_scores (A : NonconformityMeasure Z) (n : ℕ)
    (hA : Measurable (A.scoreMap n)) {ρ : Measure (Fin (n + 1) → Z)}
    (hρ : IsSymmetricTupleLaw ρ) :
    IsSymmetricTupleLaw (ρ.map (A.scoreMap n)) := by
  intro σ
  have hperm_R : Measurable fun (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) => x (σ i) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  have hperm_Z : Measurable fun (z : Fin (n + 1) → Z) (i : Fin (n + 1)) => z (σ i) :=
    Measurable.of_eval fun i => measurable_pi_apply (σ i)
  rw [Measure.map_map hperm_R hA]
  have hcomp :
      ((fun (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) => x (σ i)) ∘ A.scoreMap n) =
        (A.scoreMap n ∘ fun (z : Fin (n + 1) → Z) (i : Fin (n + 1)) => z (σ i)) := by
    funext z
    exact (A.equivariant n σ z).symm
  rw [hcomp, ← Measure.map_map hA hperm_Z, hρ σ]

theorem NonconformityMeasure.aemeasurable_scoreProcess (A : NonconformityMeasure Z)
    {μ : Measure Ω} {Z_obs : ℕ → Ω → Z} {n : ℕ} (hA : Measurable (A.scoreMap n))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ) (i : Fin (n + 1)) :
    AEMeasurable (A.scoreProcess Z_obs n i.val) μ := by
  have heq :
      A.scoreProcess Z_obs n i.val =
        (fun x : Fin (n + 1) → ℝ => x i) ∘ A.scoreMap n ∘ prefixTuple Z_obs n := by
    funext ω
    exact A.scoreProcess_coe Z_obs n i ω
  rw [heq]
  exact ((measurable_pi_apply i).comp hA).comp_aemeasurable (AEMeasurable.of_eval hZ_meas)

/-- **Exchangeability of non-conformity scores** (Section 3, line 181):
If $Z_1, \ldots, Z_{n+1}$ are exchangeable observations (`ExchangeableAt μ Z_obs (n + 1)`) and
$A^{(n+1)}$ is measurable, then the resulting non-conformity scores
$\alpha_1, \ldots, \alpha_{n+1}$ are exchangeable random variables
(`ExchangeableAt μ (A.scoreProcess Z_obs n) (n + 1)`). -/
theorem NonconformityMeasure.exchangeableAt_scoreProcess (A : NonconformityMeasure Z)
    {μ : Measure Ω} {Z_obs : ℕ → Ω → Z} {n : ℕ} (hA : Measurable (A.scoreMap n))
    (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ) :
    ExchangeableAt μ (A.scoreProcess Z_obs n) (n + 1) := by
  intro σ
  have hLHS :
      blockLaw μ (A.scoreProcess Z_obs n) (fun i : Fin (n + 1) => (σ i).val) =
        (blockLaw μ Z_obs (fun i : Fin (n + 1) => (σ i).val)).map (A.scoreMap n) := by
    rw [blockLaw_def, blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable hA.aemeasurable
        (AEMeasurable.of_eval fun i => hZ_meas (σ i))]
    congr 1
    funext ω i
    rw [Function.comp_apply, A.scoreProcess_coe, ← A.scoreMap_comp_perm]
    rfl
  have hRHS :
      prefixLaw μ (A.scoreProcess Z_obs n) (n + 1) =
        (prefixLaw μ Z_obs (n + 1)).map (A.scoreMap n) := by
    rw [prefixLaw_def, prefixLaw_def, blockLaw_def, blockLaw_def,
      AEMeasurable.map_map_of_aemeasurable hA.aemeasurable
        (AEMeasurable.of_eval fun i => hZ_meas i)]
    congr 1
    funext ω i
    exact A.scoreProcess_coe Z_obs n i ω
  rw [hLHS, hRHS, hZ.permute σ]

/-- **Lemma 1 applied to non-conformity scores** (Section 3, line 181):
For exchangeable observations $Z_1, \ldots, Z_{n+1}$ and a measurable non-conformity measure $A$,
the empirical p-value of the non-conformity scores $\alpha_1, \ldots, \alpha_{n+1}$ satisfies
$P\{U / (n + 1) > \epsilon\} \ge 1 - \epsilon$ for all $\epsilon \in [0, 1]$. -/
theorem NonconformityMeasure.measure_conformalPValue_gt_ge (A : NonconformityMeasure Z)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_obs : ℕ → Ω → Z} {n : ℕ}
    (hA : Measurable (A.scoreMap n)) (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    1 - ε ≤ μ.real {ω | ε < conformalPValue (A.scoreProcess Z_obs n) n ω} :=
  Papers.arxiv_2403_19082.measure_conformalPValue_gt_ge
    (A.exchangeableAt_scoreProcess hA hZ hZ_meas)
    (A.aemeasurable_scoreProcess hA hZ_meas) hε₀ hε₁

/-- **Theorem 1 applied to non-conformity scores** (Section 3, line 181):
For exchangeable observations $Z_1, \ldots, Z_{n+1}$ and a measurable non-negative non-conformity
measure $A$ with almost surely positive score sum, the e-test statistic $F$ of the non-conformity
scores has expectation $\mathbf{E}(F) = 1$ and satisfies $P\{F \ge 1 / \alpha\} \le \alpha$ for all
$\alpha > 0$. -/
theorem NonconformityMeasure.theorem_main_result (A : NonconformityMeasure Z)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z_obs : ℕ → Ω → Z} {n : ℕ}
    (hA : Measurable (A.scoreMap n)) (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ)
    (hnonneg : ∀ i : Fin (n + 1), 0 ≤ᵐ[μ] A.scoreProcess Z_obs n i.val)
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), A.scoreProcess Z_obs n j.val ω) :
    ∫ ω, eStatistic (A.scoreProcess Z_obs n) n ω ∂μ = 1 ∧
      ∀ ⦃α : ℝ⦄, 0 < α →
        μ.real {ω | 1 / α ≤ eStatistic (A.scoreProcess Z_obs n) n ω} ≤ α :=
  Papers.arxiv_2403_19082.theorem_main_result
    (A.exchangeableAt_scoreProcess hA hZ hZ_meas)
    (A.aemeasurable_scoreProcess hA hZ_meas) hnonneg hsum_pos

/-- **BB-predictor bound applied to non-conformity scores** (Section 3, lines 181 and 220):
For exchangeable observations $Z_1, \ldots, Z_{n+1}$, $n > 0$, $\alpha > \frac{1}{n + 1}$, and a
measurable non-negative non-conformity measure $A$ with almost surely positive score sum,
$$P\left\{\alpha_{n+1} \ge \mathrm{bbMultiplier}(n, \alpha) \times
  \frac{\alpha_1 + \cdots + \alpha_n}{n}\right\} \le \alpha.$$ -/
theorem NonconformityMeasure.measure_ge_bbMultiplier_mul_calibrationMean_le
    (A : NonconformityMeasure Z) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_obs : ℕ → Ω → Z} {n : ℕ} (hn : 0 < n)
    (hA : Measurable (A.scoreMap n)) (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ)
    (hnonneg : ∀ i : Fin (n + 1), 0 ≤ᵐ[μ] A.scoreProcess Z_obs n i.val)
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), A.scoreProcess Z_obs n j.val ω)
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    μ.real {ω | bbMultiplier n α * calibrationMean (A.scoreProcess Z_obs n) n ω ≤
      A.scoreProcess Z_obs n n ω} ≤ α :=
  Papers.arxiv_2403_19082.measure_ge_bbMultiplier_mul_calibrationMean_le hn
    (A.exchangeableAt_scoreProcess hA hZ hZ_meas)
    (A.aemeasurable_scoreProcess hA hZ_meas) hnonneg hsum_pos hα

end ScoreExchangeability

/-! ### 3. Inductive Conformal Prediction Sets and Calibration Guarantees -/

section InductivePredictionSets

/-- Given a supervised loss function `loss : X × Y → ℝ`, calibration observations
`Z_cal : Fin n → X × Y`, significance level `α`, and a test sample `x : X`, the **BB-predictor
conformal prediction region** consists of all candidate labels `y : Y` whose loss is strictly below
the BB-predictor threshold (Section 3.1, lines 220–224):
$$\Gamma^{\mathrm{BB}}_\alpha(Z_1, \ldots, Z_n; x) =
  \left\{y \in Y : \mathrm{loss}(x, y) <
    \mathrm{bbMultiplier}(n, \alpha) \cdot \frac{1}{n}\sum_{j=1}^n \mathrm{loss}(Z_j)\right\}.$$ -/
def bbPredictionSet (loss : X × Y → ℝ) {n : ℕ} (Z_cal : Fin n → X × Y) (α : ℝ) (x : X) : Set Y :=
  {y : Y | loss (x, y) < bbMultiplier n α * ((∑ j : Fin n, loss (Z_cal j)) / (n : ℝ))}

@[simp]
theorem mem_bbPredictionSet_iff (loss : X × Y → ℝ) {n : ℕ} (Z_cal : Fin n → X × Y) (α : ℝ)
    (x : X) (y : Y) :
    y ∈ bbPredictionSet loss Z_cal α x ↔
      loss (x, y) < bbMultiplier n α * ((∑ j : Fin n, loss (Z_cal j)) / (n : ℝ)) :=
  Iff.rfl

/-- Given a supervised loss function `loss : X × Y → ℝ`, calibration observations
`Z_cal : Fin n → X × Y`, significance level `ε`, and a test sample `x : X`, the **standard p-value
conformal prediction region** consists of all candidate labels `y : Y` whose empirical p-value among
`loss(Z_1), …, loss(Z_n), loss(x, y)` exceeds `ε` (Section 3.2, lines 240–248). -/
def pValuePredictionSet (loss : X × Y → ℝ) {n : ℕ} (Z_cal : Fin n → X × Y) (ε : ℝ)
    (x : X) : Set Y :=
  {y : Y | ε <
    tuplePValue (Fin.snoc (fun j : Fin n => loss (Z_cal j)) (loss (x, y))) (Fin.last n)}

@[simp]
theorem mem_pValuePredictionSet_iff (loss : X × Y → ℝ) {n : ℕ} (Z_cal : Fin n → X × Y) (ε : ℝ)
    (x : X) (y : Y) :
    y ∈ pValuePredictionSet loss Z_cal ε x ↔
      ε < tuplePValue (Fin.snoc (fun j : Fin n => loss (Z_cal j)) (loss (x, y))) (Fin.last n) :=
  Iff.rfl

variable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Coverage guarantee of the BB-predictor conformal prediction set** (Section 3.1,
lines 220–225):
For exchangeable supervised observations $Z_1, \ldots, Z_{n+1} \in X \times Y$ with $n > 0$, a
measurable non-negative loss function `loss : X × Y → ℝ` with almost surely positive total loss,
and $\alpha > \frac{1}{n + 1}$, the true test label $(Z_{n+1})_Y$ lies in the BB-prediction set
with probability at least $1 - \alpha$. -/
theorem measure_mem_bbPredictionSet_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_obs : ℕ → Ω → X × Y} {n : ℕ} (hn : 0 < n)
    (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ)
    {loss : X × Y → ℝ} (hloss : Measurable loss)
    (hnonneg : ∀ i : Fin (n + 1), ∀ᵐ ω ∂μ, 0 ≤ loss (Z_obs i.val ω))
    (hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin (n + 1), loss (Z_obs j.val ω))
    {α : ℝ} (hα : 1 / ((n : ℝ) + 1) < α) :
    1 - α ≤ μ.real {ω | (Z_obs n ω).2 ∈
      bbPredictionSet loss (fun j : Fin n => Z_obs j.val ω) α (Z_obs n ω).1} := by
  let L : ℕ → Ω → ℝ := fun k ω => loss (Z_obs k ω)
  have hL_exch : ExchangeableAt μ L (n + 1) := hZ.map_values hloss hZ_meas
  have hL_meas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ :=
    fun i => hloss.comp_aemeasurable (hZ_meas i)
  have hbb := measure_ge_bbMultiplier_mul_calibrationMean_le hn hL_exch hL_meas hnonneg hsum_pos hα
  have hcompl_null :
      NullMeasurableSet {ω | bbMultiplier n α * calibrationMean L n ω ≤ L n ω} μ := by
    have hcal_meas : AEMeasurable (calibrationMean L n) μ := by
      unfold calibrationMean calibrationSum
      exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n))
        fun j _ => hL_meas (Fin.castSucc j)).div_const _
    exact nullMeasurableSet_le (hcal_meas.const_mul _) (hL_meas (Fin.last n))
  have hset_eq :
      {ω | (Z_obs n ω).2 ∈
        bbPredictionSet loss (fun j : Fin n => Z_obs j.val ω) α (Z_obs n ω).1} =
      {ω | bbMultiplier n α * calibrationMean L n ω ≤ L n ω}ᶜ := by
    ext ω
    simp [bbPredictionSet, calibrationMean, calibrationSum, L, not_le]
  have hμ_univ : μ.real (Set.univ : Set Ω) = 1 := by
    simp [Measure.real]
  rw [hset_eq, measureReal_compl₀ hcompl_null, hμ_univ]
  linarith

/-- **Coverage guarantee of the p-value conformal prediction set** (Section 3.2, lines 240–248):
For exchangeable supervised observations $Z_1, \ldots, Z_{n+1} \in X \times Y$, a measurable loss
function `loss : X × Y → ℝ`, and $\epsilon \in [0, 1]$, the true test label $(Z_{n+1})_Y$ lies in
the p-value prediction set with probability at least $1 - \epsilon$. -/
theorem measure_mem_pValuePredictionSet_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z_obs : ℕ → Ω → X × Y} {n : ℕ}
    (hZ : ExchangeableAt μ Z_obs (n + 1))
    (hZ_meas : ∀ i : Fin (n + 1), AEMeasurable (Z_obs i.val) μ)
    {loss : X × Y → ℝ} (hloss : Measurable loss)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    1 - ε ≤ μ.real {ω | (Z_obs n ω).2 ∈
      pValuePredictionSet loss (fun j : Fin n => Z_obs j.val ω) ε (Z_obs n ω).1} := by
  let L : ℕ → Ω → ℝ := fun k ω => loss (Z_obs k ω)
  have hL_exch : ExchangeableAt μ L (n + 1) := hZ.map_values hloss hZ_meas
  have hL_meas : ∀ i : Fin (n + 1), AEMeasurable (L i.val) μ :=
    fun i => hloss.comp_aemeasurable (hZ_meas i)
  have hsnoc (ω : Ω) :
      Fin.snoc (fun j : Fin n => loss (Z_obs j.val ω)) (loss (Z_obs n ω)) =
        prefixTuple L n ω := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [prefixTuple, L]
    · intro j
      simp [prefixTuple, L]
  have hset_eq :
      {ω | (Z_obs n ω).2 ∈
        pValuePredictionSet loss (fun j : Fin n => Z_obs j.val ω) ε (Z_obs n ω).1} =
      {ω | ε < conformalPValue L n ω} := by
    ext ω
    simp [pValuePredictionSet, Prod.mk.eta, hsnoc ω, conformalPValue, conformalPValueAt]
  rw [hset_eq]
  exact measure_conformalPValue_gt_ge hL_exch hL_meas hε₀ hε₁

/-- Numerical calibration multiplier for the Section 3.1 experiment ($\alpha = 0.05 = 1 / 20$,
$n = 5000$, line 220):
`bbMultiplier 5000 (5 / 100) = 100000 / 4981 > 20`, and $\frac{1}{5001} < 0.05$. -/
theorem bbMultiplier_section_3_1 :
    (1 : ℝ) / ((5000 : ℝ) + 1) < (5 : ℝ) / 100 ∧
      bbMultiplier 5000 ((5 : ℝ) / 100) = (100000 : ℝ) / 4981 ∧
      (20 : ℝ) < bbMultiplier 5000 ((5 : ℝ) / 100) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold bbMultiplier
    norm_num
  · unfold bbMultiplier
    norm_num

end InductivePredictionSets

/-! ### 4. Monotone Transformation Invariance of Rank Statistics vs. E-Test Statistics -/

section MonotoneTransformations

/-- Section 3.2 observation (lines 257–258): applying a strictly increasing function
$\phi : \mathbb{R} \to \mathbb{R}$ to a tuple `x : Fin (n + 1) → ℝ` leaves the rank counts
`tupleRankCount` identically unchanged. -/
@[simp]
theorem tupleRankCount_comp_strictMono {n : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tupleRankCount (fun i => φ (x i)) k = tupleRankCount x k := by
  simp only [tupleRankCount, hφ.le_iff_le]

@[simp]
theorem tuplePValue_comp_strictMono {n : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    tuplePValue (fun i => φ (x i)) k = tuplePValue x k := by
  rw [tuplePValue_def, tuplePValue_def, tupleRankCount_comp_strictMono hφ]

/-- Applying any strictly increasing function $\phi : \mathbb{R} \to \mathbb{R}$ to the random
variables $L_1, \ldots, L_{n+1}$ leaves the conformal rank statistic $U$ pointwise unchanged
(Section 3.2, lines 257–258). -/
@[simp]
theorem conformalRankCount_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalRankCount (fun i ω => φ (L i ω)) n ω = conformalRankCount L n ω :=
  tupleRankCount_comp_strictMono hφ (prefixTuple L n ω) (Fin.last n)

/-- Applying any strictly increasing function $\phi : \mathbb{R} \to \mathbb{R}$ to the random
variables $L_1, \ldots, L_{n+1}$ leaves the empirical conformal p-value $U / (n + 1)$ pointwise
unchanged (Section 3.2, lines 257–258). -/
@[simp]
theorem conformalPValue_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalPValue (fun i ω => φ (L i ω)) n ω = conformalPValue L n ω :=
  tuplePValue_comp_strictMono hφ (prefixTuple L n ω) (Fin.last n)

/-- By contrast with `tuplePValue_comp_strictMono`, applying a strictly increasing positive
function $\phi : \mathbb{R} \to \mathbb{R}$ to positive observations alters their empirical mean
and their e-test statistic $F$ (Section 3.2, lines 257–258). -/
theorem exists_strictMono_eStatistic_ne :
    ∃ (φ : ℝ → ℝ) (x : Fin 2 → ℝ),
      StrictMono φ ∧
      (∀ i : Fin 2, 0 < x i) ∧
      (∀ i : Fin 2, 0 < φ (x i)) ∧
      tuplePValue (fun i => φ (x i)) (Fin.last 1) = tuplePValue x (Fin.last 1) ∧
      tupleEStatistic (fun i => φ (x i)) (Fin.last 1) ≠ tupleEStatistic x (Fin.last 1) := by
  have hmono : StrictMono (fun t : ℝ => t + 1) := fun a b hab => by linarith
  refine ⟨fun t => t + 1, ![1, 3], hmono, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · exact tuplePValue_comp_strictMono hmono ![1, 3] (Fin.last 1)
  · simp [tupleEStatistic, tupleEmpiricalMean, Fin.sum_univ_two, Fin.last]
    norm_num

end MonotoneTransformations

/-! ### 5. Joint Intended-Domain Non-Vacuity Verification -/

section NonVacuity

open PaperLib.ProbabilityTheory

/-- Concrete non-degenerate sample space `Fin 2 → ℝ` equipped with `singleBallUrnLaw 2`, providing
non-constant, non-negative, exchangeable random variables $L_1, L_2$ with almost surely positive
total sum $L_1 + L_2 = 1 > 0$ that jointly inhabit the hypotheses of Lemma 1, Theorem 1,
Corollary 1.1, and the BB-predictor bound. -/
theorem joint_nonvacuity_etest_conformal :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (μ : Measure Ω₀) (_ : IsProbabilityMeasure μ)
      (L : ℕ → Ω₀ → ℝ),
      ExchangeableAt μ L 2 ∧
      (∀ i : Fin 2, AEMeasurable (L i.val) μ) ∧
      (∀ i : Fin 2, 0 ≤ᵐ[μ] L i.val) ∧
      (∀ᵐ ω ∂μ, 0 < ∑ j : Fin 2, L j.val ω) ∧
      (∃ ω₁ ω₂ : Ω₀, L 0 ω₁ ≠ L 0 ω₂) ∧
      ∫ ω, eStatistic L 1 ω ∂μ = 1 ∧
      μ.real {ω | 1 / ((3 : ℝ) / 4) ≤ eStatistic L 1 ω} ≤ (3 : ℝ) / 4 ∧
      μ.real {ω | bbMultiplier 1 ((3 : ℝ) / 4) ≤ calibrationRatio L 1 ω} ≤ (3 : ℝ) / 4 ∧
      (1 : ℝ) - (1 : ℝ) / 4 ≤ μ.real {ω | (1 : ℝ) / 4 < conformalPValue L 1 ω} := by
  let μ : Measure (Fin 2 → ℝ) := singleBallUrnLaw 2
  let L : ℕ → (Fin 2 → ℝ) → ℝ := fun k ω => |singleBallUrnProcess 2 k ω| + 1
  have hL_meas : ∀ i : Fin 2, AEMeasurable (L i.val) μ := by
    intro i
    exact ((continuous_abs.measurable.comp (measurable_singleBallUrnProcess 2 i.val)).add_const
      1).aemeasurable
  have hL_exch : ExchangeableAt μ L 2 := by
    have hmap : Measurable (fun t : ℝ => |t| + 1) :=
      continuous_abs.measurable.add_const 1
    have hexch_proc : ExchangeableAt μ (singleBallUrnProcess 2) 2 := by
      rw [exchangeableAt_iff_isSymmetricTupleLaw_prefixLaw
        (fun i => (measurable_singleBallUrnProcess 2 i.val).aemeasurable),
        prefixLaw_singleBallUrnProcess]
      exact isSymmetricTupleLaw_singleBallUrnLaw 2
    exact hexch_proc.map_values hmap
      (fun i => (measurable_singleBallUrnProcess 2 i.val).aemeasurable)
  have hnonneg : ∀ i : Fin 2, 0 ≤ᵐ[μ] L i.val := by
    intro i
    exact Filter.Eventually.of_forall fun ω => by
      dsimp [L]
      positivity
  have hsum_pos : ∀ᵐ ω ∂μ, 0 < ∑ j : Fin 2, L j.val ω := by
    exact Filter.Eventually.of_forall fun ω => by
      refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
      dsimp [L]
      positivity
  have hne : ∃ ω₁ ω₂ : Fin 2 → ℝ, L 0 ω₁ ≠ L 0 ω₂ := by
    refine ⟨fun _ => 0, fun _ => 1, ?_⟩
    simp [L, singleBallUrnProcess]
  refine ⟨Fin 2 → ℝ, inferInstance, μ, inferInstance, L, hL_exch, hL_meas, hnonneg, hsum_pos,
    hne,
    integral_eStatistic_eq_one hL_exch hL_meas hnonneg hsum_pos,
    measure_eStatistic_ge_inv_le hL_exch hL_meas hnonneg (by norm_num),
    measure_calibrationRatio_ge_bbMultiplier_le Nat.one_pos hL_exch hL_meas hnonneg (by norm_num),
    measure_conformalPValue_gt_ge hL_exch hL_meas (by norm_num) (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2403_19082
