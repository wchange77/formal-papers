module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Meng He, Chuan Huang, Hengtao He,
   Shenghui Song, Jun Zhang, Khaled B. Letaief, "Model-Driven Deep Learning for Distributed
   Detection with Low-Bit Quantization", arXiv:2610.21759 (v1),
   https://arxiv.org/abs/2610.21759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_21759.BinaryQuantization
public import Papers.arxiv_2610_21759.MultiBitDetection

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model-Driven Training Objectives, Post-Training PMF Estimation, and Plug-In MAP Fusion

Formalizes Section V (`sec:training_pmf_estimation`) and the random-polarity signal-presence
observation model of Section VI (`sec:simulation`, eqs. (47)–(49)) of *Model-Driven Deep Learning
for Distributed Detection with Low-Bit Quantization* (`arXiv:2610.21759v1`).

## Main declarations

* `Papers.«arxiv-2610.21759».binaryEmpiricalPMF`, `Papers.«arxiv-2610.21759».binaryEmpiricalLoss`,
  `Papers.«arxiv-2610.21759».multibitEmpiricalPMF`,
  `Papers.«arxiv-2610.21759».bhattacharyyaCoeff`,
  `Papers.«arxiv-2610.21759».multibitEmpiricalLoss`,
  `Papers.«arxiv-2610.21759».multibitEmpiricalLoss_le_iff_bhattacharyya_le`:
  mini-batch empirical class-conditional PMFs, empirical binary MAPDEP objective
  (`\eqref{eq:binary_empirical_training_loss}`), log-domain Bhattacharyya multi-bit training
  objective (`\eqref{eq:multibit_empirical_training_loss}`), and monotone equivalence to the
  Bhattacharyya upper bound (`\eqref{eq:multibit_loss}`).
* `Papers.«arxiv-2610.21759».unifiedControllerDist`,
  `Papers.«arxiv-2610.21759».smoothedPMFEstimate`,
  `Papers.«arxiv-2610.21759».isProbVec_smoothedPMFEstimate`,
  `Papers.«arxiv-2610.21759».estimatedLevelLLRWeight`,
  `Papers.«arxiv-2610.21759».pluginLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».pluginMapRule`,
  `Papers.«arxiv-2610.21759».pluginLogPosteriorOdds_two_eq_binary`,
  `Papers.«arxiv-2610.21759».pluginMapRule_eq_analytical_of_exact`:
  unified resolution-agnostic output distribution (`\eqref{eq:unified_output_distribution}`),
  Laplace-smoothed post-training PMF estimator (`\eqref{eq:unified_PMF_estimation}`), plug-in
  log-posterior odds and MAP rule (`\eqref{eq:estimated_level_LLR_weight}`–
  `\eqref{eq:unified_plugin_MAP_rule}`), specialization to the binary analytical MAP detector, and
  coincidence with the exact analytical MAP detector when estimated PMFs match true PMFs.
* `Papers.«arxiv-2610.21759».randomPolarityPDF₀`, `Papers.«arxiv-2610.21759».randomPolarityPDF₁`,
  `Papers.«arxiv-2610.21759».randomPolarityMeasure₀`,
  `Papers.«arxiv-2610.21759».randomPolarityMeasure₁`,
  `Papers.«arxiv-2610.21759».symmetricTailController`:
  Section VI random-polarity Gaussian mixture signal-presence model and concrete two-sided
  probability controller jointly inhabiting the framework's hypotheses.

## Source correspondence

* `\label{eq:binary_training_PMF_estimate}` & `\label{eq:binary_empirical_training_loss}`:
  `Papers.«arxiv-2610.21759».binaryEmpiricalPMF`, `Papers.«arxiv-2610.21759».binaryEmpiricalLoss`.
* `\label{eq:multibit_training_PMF_estimate}` & `\label{eq:multibit_empirical_training_loss}`:
  `Papers.«arxiv-2610.21759».multibitEmpiricalPMF`,
  `Papers.«arxiv-2610.21759».multibitEmpiricalLoss`,
  `Papers.«arxiv-2610.21759».multibitEmpiricalLoss_le_iff_bhattacharyya_le`.
* `\label{eq:unified_output_distribution}`: `Papers.«arxiv-2610.21759».unifiedControllerDist`.
* `\label{eq:unified_PMF_estimation}`: `Papers.«arxiv-2610.21759».smoothedPMFEstimate`,
  `Papers.«arxiv-2610.21759».smoothedPMFEstimate_pos`,
  `Papers.«arxiv-2610.21759».isProbVec_smoothedPMFEstimate`.
* `\label{eq:estimated_level_LLR_weight}`, `\label{eq:unified_plugin_MAP_LLR}`, &
  `\label{eq:unified_plugin_MAP_rule}`:
  `Papers.«arxiv-2610.21759».estimatedLevelLLRWeight`,
  `Papers.«arxiv-2610.21759».pluginLogPosteriorOdds`,
  `Papers.«arxiv-2610.21759».pluginMapRule`,
  `Papers.«arxiv-2610.21759».pluginLogPosteriorOdds_two_eq_binary`,
  `Papers.«arxiv-2610.21759».pluginMapRule_eq_analytical_of_exact`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_21759

/-! ### Empirical mini-batch PMFs and model-driven training objectives (Section V.A) -/

section TrainingObjectives

/-- Mini-batch empirical class-conditional positive-output probability
$\widehat{\gamma}_{\Phi, i}^{\mathrm{tr}} = \frac{1}{B} \sum_{t=1}^B G_\Phi(x_{t,i}^{\mathrm{tr}})$
for binary quantization (`\eqref{eq:binary_training_PMF_estimate}`). -/
noncomputable def binaryEmpiricalPMF {B : ℕ} (G : ℝ → ℝ) (x : Fin B → ℝ) : ℝ :=
  (∑ t : Fin B, G (x t)) / B

lemma binaryEmpiricalPMF_nonneg {B : ℕ} {G : ℝ → ℝ} {x : Fin B → ℝ}
    (hG : ∀ t, 0 ≤ G (x t)) : 0 ≤ binaryEmpiricalPMF G x :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ hG t) (Nat.cast_nonneg B)

lemma binaryEmpiricalPMF_le_one {B : ℕ} (hB : 0 < B) {G : ℝ → ℝ} {x : Fin B → ℝ}
    (hG : ∀ t, G (x t) ≤ 1) : binaryEmpiricalPMF G x ≤ 1 := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [binaryEmpiricalPMF, div_le_one hBpos]
  calc ∑ t : Fin B, G (x t) ≤ ∑ _t : Fin B, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ hG t
    _ = B := by simp

/-- Empirical mini-batch training objective $\widehat{\mathcal{L}}_{\Phi}^{\mathrm{Binary}}$
for binary quantization (`\eqref{eq:binary_empirical_training_loss}`). -/
def binaryEmpiricalLoss (K : ℕ) (π₀ π₁ γhat₀ γhat₁ : ℝ) : ℝ :=
  binaryMapdep K π₀ π₁ γhat₀ γhat₁

/-- Mini-batch empirical class-conditional level PMF
$\widehat{\gamma}_{\Phi, i, l}^{\mathrm{tr}} = \frac{1}{B} \sum_{t=1}^B
[\mathbf{q}_\Phi(x_{t,i}^{\mathrm{tr}})]_l$ (`\eqref{eq:multibit_training_PMF_estimate}`). -/
noncomputable def multibitEmpiricalPMF {B L : ℕ} (q : ℝ → Fin L → ℝ) (x : Fin B → ℝ)
    (l : Fin L) : ℝ :=
  (∑ t : Fin B, q (x t) l) / B

/-- For `B ≥ 1`, averaging valid sample PMFs produces a valid probability vector on `Fin L`
(`\eqref{eq:multibit_training_PMF_estimate}`). -/
theorem isProbVec_multibitEmpiricalPMF {B L : ℕ} (hB : 0 < B) {q : ℝ → Fin L → ℝ}
    {x : Fin B → ℝ} (hq : ∀ t, IsProbVec (q (x t))) :
    IsProbVec (multibitEmpiricalPMF q x) := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  refine ⟨fun l ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ (hq t).1 l) (Nat.cast_nonneg B), ?_⟩
  simp only [multibitEmpiricalPMF, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hsum : ∑ t : Fin B, ∑ l : Fin L, q (x t) l = (B : ℝ) := by
    simp_rw [(hq _).2]
    simp
  rw [hsum, div_self hBne]

/-- Tree-controller specialization of `isProbVec_multibitEmpiricalPMF`: for any branching
probability controller `G` taking values in `[0, 1]` and `B ≥ 1`, `multibitEmpiricalPMF` of
`treeLevelProb ∘ G` is a valid probability vector. -/
theorem isProbVec_multibitEmpiricalPMF_tree {B M : ℕ} (hB : 0 < B)
    {G : ℝ → Fin (2 ^ M - 1) → ℝ} (hG : ∀ x v, 0 ≤ G x v ∧ G x v ≤ 1)
    (x : Fin B → ℝ) :
    IsProbVec (multibitEmpiricalPMF (fun y ↦ treeLevelProb (G y)) x) :=
  isProbVec_multibitEmpiricalPMF hB fun t ↦ isProbVec_treeLevelProb (hG (x t))

/-- Discrete Bhattacharyya coefficient $\sum_{l=0}^{L-1} \sqrt{\gamma_0(l)\,\gamma_1(l)}$. -/
noncomputable def bhattacharyyaCoeff {L : ℕ} (γ₀ γ₁ : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, Real.sqrt (γ₀ l * γ₁ l)

lemma bhattacharyyaCoeff_nonneg {L : ℕ} (γ₀ γ₁ : Fin L → ℝ) :
    0 ≤ bhattacharyyaCoeff γ₀ γ₁ :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

lemma bhattacharyyaCoeff_le_one {L : ℕ} {γ₀ γ₁ : Fin L → ℝ}
    (hγ₀ : IsProbVec γ₀) (hγ₁ : IsProbVec γ₁) :
    bhattacharyyaCoeff γ₀ γ₁ ≤ 1 := by
  calc bhattacharyyaCoeff γ₀ γ₁
      ≤ ∑ l : Fin L, (γ₀ l + γ₁ l) / 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h0 := hγ₀.1 l
        have h1 := hγ₁.1 l
        have hsq : 0 ≤ (Real.sqrt (γ₀ l) - Real.sqrt (γ₁ l)) ^ 2 := sq_nonneg _
        rw [Real.sqrt_mul h0]
        nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1]
    _ = (∑ l : Fin L, γ₀ l + ∑ l : Fin L, γ₁ l) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by rw [hγ₀.2, hγ₁.2]; norm_num

/-- Log-domain Bhattacharyya surrogate training objective
$\widehat{\mathcal{L}}_{\Phi}^{\mathrm{Multi}} = \log \left(\sum_{l=0}^{L-1}
\sqrt{\widehat{\gamma}_{\Phi,0,l}^{\mathrm{tr}}\,\widehat{\gamma}_{\Phi,1,l}^{\mathrm{tr}}}\right)$
(`\eqref{eq:multibit_empirical_training_loss}`). -/
noncomputable def multibitEmpiricalLoss {L : ℕ} (γhat₀ γhat₁ : Fin L → ℝ) : ℝ :=
  Real.log (bhattacharyyaCoeff γhat₀ γhat₁)

/-- For any valid probability vectors `γhat₀, γhat₁`, `multibitEmpiricalLoss γhat₀ γhat₁ ≤ 0`. -/
theorem multibitEmpiricalLoss_nonpos {L : ℕ} {γhat₀ γhat₁ : Fin L → ℝ}
    (hγ₀ : IsProbVec γhat₀) (hγ₁ : IsProbVec γhat₁) :
    multibitEmpiricalLoss γhat₀ γhat₁ ≤ 0 :=
  Real.log_nonpos (bhattacharyyaCoeff_nonneg γhat₀ γhat₁) (bhattacharyyaCoeff_le_one hγ₀ hγ₁)

/-- Monotone equivalence (`Section V.A`): for fixed positive priors `π₀, π₁` and `K ≥ 1` sensors,
minimizing the log-domain Bhattacharyya objective `multibitEmpiricalLoss` is equivalent to
minimizing the Bhattacharyya upper bound $\sqrt{\pi_0\pi_1}
(\sum_l \sqrt{\gamma_{0,l}\gamma_{1,l}})^K$ in `\eqref{eq:multibit_loss}`. -/
theorem multibitEmpiricalLoss_le_iff_bhattacharyya_le {L K : ℕ} (hK : 0 < K)
    {π₀ π₁ : ℝ} (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁)
    {γ₀ γ₁ γ₀' γ₁' : Fin L → ℝ}
    (hb : 0 < bhattacharyyaCoeff γ₀ γ₁) (hb' : 0 < bhattacharyyaCoeff γ₀' γ₁') :
    multibitEmpiricalLoss γ₀ γ₁ ≤ multibitEmpiricalLoss γ₀' γ₁' ↔
      Real.sqrt (π₀ * π₁) * (bhattacharyyaCoeff γ₀ γ₁) ^ K ≤
        Real.sqrt (π₀ * π₁) * (bhattacharyyaCoeff γ₀' γ₁') ^ K := by
  have hsqrt_pos : 0 < Real.sqrt (π₀ * π₁) := Real.sqrt_pos.mpr (mul_pos hπ₀ hπ₁)
  rw [multibitEmpiricalLoss, multibitEmpiricalLoss, Real.log_le_log_iff hb hb',
    mul_le_mul_iff_right₀ hsqrt_pos, pow_le_pow_iff_left₀ hb.le hb'.le (Nat.ne_of_gt hK)]

end TrainingObjectives

/-! ### Post-training smoothed PMF estimation and plug-in MAP fusion (Section V.B) -/

section PostTrainingPlugIn

/-- Unified resolution-agnostic level distribution $\mathbf{r}_{\Phi^*}(x) \in [0, 1]^{2^M}$
induced by a binary controller `G₁` when $M = 1$ ($L = 2$) and by a tree controller `GM` when
$M \ne 1$ (`\eqref{eq:unified_output_distribution}`). -/
def unifiedControllerDist (M : ℕ) (G₁ : ℝ → ℝ) (GM : ℝ → Fin (2 ^ M - 1) → ℝ)
    (x : ℝ) (l : Fin (2 ^ M)) : ℝ :=
  if M = 1 then
    binaryBernoulliPMF (G₁ x) ⟨l.1 % 2, Nat.mod_lt _ (by decide)⟩
  else
    treeLevelProb (GM x) l

/-- For any `M ≥ 1`, `unifiedControllerDist` defines a valid probability vector at every `x : ℝ`. -/
theorem isProbVec_unifiedControllerDist {M : ℕ} (hM : 1 ≤ M)
    {G₁ : ℝ → ℝ} (hG₁ : ∀ x, 0 ≤ G₁ x ∧ G₁ x ≤ 1)
    {GM : ℝ → Fin (2 ^ M - 1) → ℝ} (hGM : ∀ x v, 0 ≤ GM x v ∧ GM x v ≤ 1)
    (x : ℝ) :
    IsProbVec (unifiedControllerDist M G₁ GM x) := by
  by_cases h1 : M = 1
  · subst h1
    have hb := isProbVec_binaryBernoulliPMF (hG₁ x).1 (hG₁ x).2
    refine ⟨fun l ↦ ?_, ?_⟩
    · simp only [unifiedControllerDist, ↓reduceIte]
      exact hb.1 _
    · simp only [unifiedControllerDist, ↓reduceIte]
      have hmod : ∀ l : Fin (2 ^ 1), (⟨l.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
          ⟨l.1, by simpa using l.2⟩ := by
        intro l
        ext
        exact Nat.mod_eq_of_lt (by simpa using l.2)
      simp_rw [hmod]
      simp [Fin.sum_univ_two]
  · have ht := isProbVec_treeLevelProb (hGM x)
    refine ⟨fun l ↦ ?_, ?_⟩
    · simp only [unifiedControllerDist, ite_eq_right h1]
      exact ht.1 l
    · simp only [unifiedControllerDist, ite_eq_right h1]
      exact ht.2

/-- Laplace-smoothed post-training class-conditional PMF estimator
$\widetilde{\gamma}_{i, l} = \frac{\sum_{t=1}^{N_i}
[\mathbf{r}_{\Phi^*}(x_{t,i}^{\mathrm{pmf}})]_l + \alpha}{N_i + L\alpha}$
(`\eqref{eq:unified_PMF_estimation}`). -/
noncomputable def smoothedPMFEstimate {N L : ℕ} (r : ℝ → Fin L → ℝ) (x : Fin N → ℝ)
    (α : ℝ) (l : Fin L) : ℝ :=
  ((∑ t : Fin N, r (x t) l) + α) / (N + L * α)

/-- For smoothing parameter $\alpha > 0$ and $L \ge 1$, every smoothed PMF entry is strictly
positive (`\eqref{eq:unified_PMF_estimation}`). -/
theorem smoothedPMFEstimate_pos {N L : ℕ} (hL : 0 < L) {α : ℝ} (hα : 0 < α)
    {r : ℝ → Fin L → ℝ} {x : Fin N → ℝ} (hr : ∀ t l, 0 ≤ r (x t) l) (l : Fin L) :
    0 < smoothedPMFEstimate r x α l := by
  have hnum : 0 < (∑ t : Fin N, r (x t) l) + α :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun t _ ↦ hr t l) hα
  have hden : 0 < (N : ℝ) + (L : ℝ) * α :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (mul_pos (Nat.cast_pos.mpr hL) hα)
  exact div_pos hnum hden

/-- For smoothing parameter $\alpha > 0$ and $L \ge 1$, `smoothedPMFEstimate` forms a valid
probability vector on `Fin L` (`\eqref{eq:unified_PMF_estimation}`). -/
theorem isProbVec_smoothedPMFEstimate {N L : ℕ} (hL : 0 < L) {α : ℝ} (hα : 0 < α)
    {r : ℝ → Fin L → ℝ} {x : Fin N → ℝ} (hr : ∀ t, IsProbVec (r (x t))) :
    IsProbVec (smoothedPMFEstimate r x α) := by
  have hden_pos : 0 < (N : ℝ) + (L : ℝ) * α :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (mul_pos (Nat.cast_pos.mpr hL) hα)
  refine ⟨fun l ↦ (smoothedPMFEstimate_pos hL hα (fun t j ↦ (hr t).1 j) l).le, ?_⟩
  simp only [smoothedPMFEstimate, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]
  have hsum : ∑ t : Fin N, ∑ l : Fin L, r (x t) l = (N : ℝ) := by
    simp_rw [(hr _).2]
    simp
  rw [hsum, div_self (ne_of_gt hden_pos)]

/-- Estimated level-wise log-likelihood ratio weight
$\widetilde{w}_l = \log(\widetilde{\gamma}_{1, l} / \widetilde{\gamma}_{0, l})$
(`\eqref{eq:estimated_level_LLR_weight}`). -/
noncomputable def estimatedLevelLLRWeight {L : ℕ} (γtilde₀ γtilde₁ : Fin L → ℝ)
    (l : Fin L) : ℝ :=
  Real.log (γtilde₁ l / γtilde₀ l)

/-- Plug-in log-posterior odds
$\widehat{\Lambda}(\mathbf{n}) = \log(\pi_1 / \pi_0) + \sum_{l=0}^{L-1} n_l \widetilde{w}_l$
(`\eqref{eq:unified_plugin_MAP_LLR}`). -/
noncomputable def pluginLogPosteriorOdds {L : ℕ} (π₀ π₁ : ℝ) (γtilde₀ γtilde₁ : Fin L → ℝ)
    (n : Fin L → ℕ) : ℝ :=
  Real.log (π₁ / π₀) + ∑ l : Fin L, (n l : ℝ) * estimatedLevelLLRWeight γtilde₀ γtilde₁ l

/-- Plug-in MAP decision rule $\widehat{H}_{\mathrm{plug\text{-}in}}(\mathbf{n})$ deciding $H_1$
(`1`) when $\widehat{\Lambda}(\mathbf{n}) \ge 0$ and $H_0$ (`0`) otherwise
(`\eqref{eq:unified_plugin_MAP_rule}`). -/
noncomputable def pluginMapRule {L : ℕ} (π₀ π₁ : ℝ) (γtilde₀ γtilde₁ : Fin L → ℝ)
    (n : Fin L → ℕ) : Fin 2 :=
  if 0 ≤ pluginLogPosteriorOdds π₀ π₁ γtilde₀ γtilde₁ n then 1 else 0

/-- For $L = 2$ and count vector $\mathbf{n} = [K - s, s]^T$, the unified plug-in log-posterior
odds reduces identically to the binary analytical log-posterior odds (`Section V.B`). -/
theorem pluginLogPosteriorOdds_two_eq_binary (K s : ℕ) (π₀ π₁ γ₀ γ₁ : ℝ) :
    pluginLogPosteriorOdds π₀ π₁ (binaryBernoulliPMF γ₀) (binaryBernoulliPMF γ₁) ![K - s, s] =
      binaryLogPosteriorOdds K π₀ π₁ γ₀ γ₁ s := by
  rw [binaryLogPosteriorOdds_def]
  simp only [pluginLogPosteriorOdds, estimatedLevelLLRWeight,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, binaryBernoulliPMF_zero,
    binaryBernoulliPMF_one]
  ring

/-- When the estimated class-conditional PMFs coincide with the true class-conditional PMFs,
the plug-in log-posterior odds and plug-in MAP decision rule coincide identically with the
analytical multi-bit MAP detector (`Section V.B`). -/
theorem pluginMapRule_eq_analytical_of_exact {L : ℕ} (π₀ π₁ : ℝ) (γ₀ γ₁ : Fin L → ℝ)
    (n : Fin L → ℕ) :
    pluginLogPosteriorOdds π₀ π₁ γ₀ γ₁ n = multibitLogPosteriorOdds π₀ π₁ γ₀ γ₁ n ∧
      pluginMapRule π₀ π₁ γ₀ γ₁ n = multibitAnalyticalMapRule π₀ π₁ γ₀ γ₁ n := by
  refine ⟨rfl, rfl⟩

end PostTrainingPlugIn

/-! ### Random-polarity Gaussian mixture observation model (Section VI) -/

section RandomPolarityModel

/-- Observation probability density $f_0(x) = \mathcal{N}(x; 0, 1)$ under null hypothesis $H_0$
in the random-polarity signal-presence model (`Section VI`, eq. (48)). -/
noncomputable def randomPolarityPDF₀ (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Observation probability density
$f_1(x) = \frac{1}{2}\mathcal{N}(x; -A, 1) + \frac{1}{2}\mathcal{N}(x; A, 1)$
under alternative hypothesis $H_1$ with signal amplitude `A : ℝ` (`Section VI`, eq. (49)). -/
noncomputable def randomPolarityPDF₁ (A x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal (-A) 1 x + (1 / 2 : ℝ) * gaussianPDFReal A 1 x

lemma randomPolarityPDF₀_pos (x : ℝ) : 0 < randomPolarityPDF₀ x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma randomPolarityPDF₁_pos (A x : ℝ) : 0 < randomPolarityPDF₁ A x := by
  unfold randomPolarityPDF₁
  have h1 := gaussianPDFReal_pos (-A) 1 x one_ne_zero
  have h2 := gaussianPDFReal_pos A 1 x one_ne_zero
  linarith

/-- Class-conditional observation law $\mathcal{N}(0, 1)$ under $H_0$ (`Section VI`). -/
noncomputable def randomPolarityMeasure₀ : Measure ℝ :=
  gaussianReal 0 1

/-- Class-conditional observation law $\frac{1}{2}\mathcal{N}(-A, 1) + \frac{1}{2}\mathcal{N}(A, 1)$
under $H_1$ (`Section VI`). -/
noncomputable def randomPolarityMeasure₁ (A : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (-A) 1 + (1 / 2 : ℝ≥0∞) • gaussianReal A 1

instance instIsProbabilityMeasure_randomPolarityMeasure₀ :
    IsProbabilityMeasure randomPolarityMeasure₀ := by
  dsimp [randomPolarityMeasure₀]
  infer_instance

instance instIsProbabilityMeasure_randomPolarityMeasure₁ (A : ℝ) :
    IsProbabilityMeasure (randomPolarityMeasure₁ A) := by
  refine ⟨?_⟩
  simp only [randomPolarityMeasure₁, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Two-sided symmetric logistic probability controller $G_\tau(x) = (1 + \exp(-(|x| - \tau)))^{-1}$
capturing the non-contiguous two-tail activation for antipodal signal detection (`Section VI.B`). -/
noncomputable def symmetricTailController (τ x : ℝ) : ℝ :=
  1 / (1 + Real.exp (- (|x| - τ)))

lemma measurable_symmetricTailController (τ : ℝ) :
    Measurable (symmetricTailController τ) := by
  unfold symmetricTailController
  fun_prop

lemma symmetricTailController_pos (τ x : ℝ) : 0 < symmetricTailController τ x := by
  unfold symmetricTailController
  positivity

lemma symmetricTailController_lt_one (τ x : ℝ) : symmetricTailController τ x < 1 := by
  unfold symmetricTailController
  have hexp : 0 < Real.exp (-(|x| - τ)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

/-- Non-vacuity witness on the random-polarity Gaussian mixture model (`Section VI`): with
`K = 20` sensors, equal priors $\pi_0 = \pi_1 = 1/2$, signal amplitude $A = 1.4111$, and the
two-sided controller `symmetricTailController 1`, the induced binary controller kernel is a
valid Markov kernel, the random-polarity observation measures are probability measures, and
Bayes' MAP rule attains minimum detection error probability matching `binaryMapdep`. -/
theorem randomPolarity_intended_domain_nonvacuity :
    let μ₀ := randomPolarityMeasure₀
    let μ₁ := randomPolarityMeasure₁ (14111 / 10000)
    let G := symmetricTailController 1
    let κ := binaryControllerKernel G (measurable_symmetricTailController 1)
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧ IsMarkovKernel κ ∧
      mapDetectionErrorProb (1 / 2) (1 / 2)
        (iidProbVec 20 (condMsgProb κ μ₀)) (iidProbVec 20 (condMsgProb κ μ₁)) =
        binaryMapdep 20 (1 / 2) (1 / 2) (condMsgProb κ μ₀ 1) (condMsgProb κ μ₁ 1) := by
  intro μ₀ μ₁ G κ
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ (symmetricTailController_pos 1 x).le
  have hG1 : ∀ x, G x ≤ 1 := fun x ↦ (symmetricTailController_lt_one 1 x).le
  have hκ : IsMarkovKernel κ := isMarkovKernel_binaryControllerKernel hG0 hG1
  refine ⟨inferInstance, inferInstance, hκ, ?_⟩
  rw [condMsgProb_binaryControllerKernel_eq (measurable_symmetricTailController 1) hG0 hG1 μ₀,
    condMsgProb_binaryControllerKernel_eq (measurable_symmetricTailController 1) hG0 hG1 μ₁]
  exact mapdep_binary_eq_binomial_sum 20 (1 / 2) (1 / 2)
    (∫ x, G x ∂μ₀) (∫ x, G x ∂μ₁)

end RandomPolarityModel

end Papers.arxiv_2610_21759
