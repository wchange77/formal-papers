module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15847.Generalization
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Loss-Aware Task Reduction, Fano Predictability, Binary Illustration, and Non-Vacuity Witness

This module formalizes loss-aware task reduction (Corollary 4, Section X), Fano
predictability-based generalization bounds (Corollary 5, Section X), the binary symmetric task
illustration (Section XI and Appendix J), and a joint continuous-learner non-vacuity witness for
the main generalization theorems from Amirreza Zamani, Parastoo Sadeghi, and Mikael Skoglund,
*"Residual-Information Generalization Bounds Under Selective Privacy: Extended Version"*
(`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `populationRisk_comp_eq`, `empiricalRisk_comp_eq`, `genError_comp_eq`,
  `cor_task_reduction_info_le`, `cor_task_reduction_gen_le`, `shannonEntropyRVReal_comp_le_self`,
  `condEntropyRVReal_comp_left_le`, `residualInfoCertRV_comp_le`,
  `residualInfoCert_map_prodMap_le`: loss-aware task reduction $R = \phi(Y)$ for standard Borel
  learners and coarsening entropy inequalities.
- `predictionError`, `condEntropyReal_swap_le_fano`, `cor_fano_gen_le`: decoder prediction error
  $p_e = \Pr[g(X) \ne Y]$, Fano conditional-entropy upper bound, and predictability-based
  generalization bound for standard Borel learners.
- `bernoulliBoolMeasure`, `shannonEntropyReal_bernoulliBoolMeasure`, `binarySymmetricJoint`,
  `fst_binarySymmetricJoint`, `shannonEntropyReal_snd_binarySymmetricJoint`,
  `condEntropyReal_swap_binarySymmetricJoint`, `binary_illustration_gen_le`,
  `binary_illustration_compression_gen_le`, `hasDerivAt_binEntropy_pos`,
  `strictMonoOn_binEntropy_Icc`: binary symmetric task model $Y = X \oplus N$ with
  $X \sim \mathrm{Bernoulli}(1/2)$ and $N \sim \mathrm{Bernoulli}(\theta)$, exact task and
  conditional entropies, $[0, 1]$-loss generalization bounds for standard Borel learners, and
  strict monotonicity of the binary entropy floor on $[0, 1/2]$.
- `main_theorems_nonvacuity_witness`: concrete joint witness on $W = \mathbb{R}$, $n = 2$, and
  $\mathrm{binarySymmetricJoint}(1/4)$ satisfying all hypotheses and conclusions of
  `thm_main_gen_le`, `thm_compression_gen_le`, `thm_individual_gen_le`,
  `binary_illustration_gen_le`, and `cor_fano_gen_le` simultaneously.

## Source correspondence

- `\label{eq:task-reduction}`, `\label{eq:coarsening-entropies}`: `populationRisk_comp_eq`,
  `empiricalRisk_comp_eq`, `genError_comp_eq`, `cor_task_reduction_info_le`,
  `cor_task_reduction_gen_le`, `shannonEntropyRVReal_comp_le_self`,
  `condEntropyRVReal_comp_left_le`, `residualInfoCertRV_comp_le`,
  `residualInfoCert_map_prodMap_le`.
- `\label{eq:prediction-error}`,
  `\label{eq:fano-gen}`: `predictionError`, `condEntropyReal_swap_le_fano`, `cor_fano_gen_le`.
- `\label{eq:binary-entropy}`, `\label{eq:app-binary-derivative}`:
  `bernoulliBoolMeasure`, `shannonEntropyReal_bernoulliBoolMeasure`, `binarySymmetricJoint`,
  `fst_binarySymmetricJoint`, `shannonEntropyReal_snd_binarySymmetricJoint`,
  `condEntropyReal_swap_binarySymmetricJoint`, `binary_illustration_gen_le`,
  `binary_illustration_compression_gen_le`, `hasDerivAt_binEntropy_pos`,
  `strictMonoOn_binEntropy_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

section TaskReductionAndFano
variable {Ω W X Y R : Type*} [MeasurableSpace Ω]

/-- If a loss factors as $\ell(w, y) = \widetilde{\ell}(w, \phi(y))$ through a reduction map
$\phi : Y \to R$ into a finite measurable singleton space $R$, the population risk under $P_Y$
equals the population risk of $\widetilde{\ell}$ under $(P_Y).\mathrm{map}\; \phi$. -/
theorem populationRisk_comp_eq [MeasurableSpace Y] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (P_Y : Measure Y) (ℓ_tilde : W → R → ℝ) {φ : Y → R}
    (hφ : Measurable φ) (w : W) :
    populationRisk P_Y (fun w y ↦ ℓ_tilde w (φ y)) w =
      populationRisk (P_Y.map φ) ℓ_tilde w := by
  have : DiscreteMeasurableSpace R := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  rw [populationRisk_def, populationRisk_def,
    integral_map hφ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Empirical risk invariance under a task reduction $\ell(w, y) = \widetilde{\ell}(w, \phi(y))$. -/
theorem empiricalRisk_comp_eq {n : ℕ} (ℓ_tilde : W → R → ℝ) (φ : Y → R) (w : W)
    (y : Fin n → Y) :
    empiricalRisk (fun w y ↦ ℓ_tilde w (φ y)) w y =
      empiricalRisk ℓ_tilde w (fun i ↦ φ (y i)) := by
  rw [empiricalRisk_def, empiricalRisk_def]

/-- Generalization error invariance under a task reduction
$\ell(w, y) = \widetilde{\ell}(w, \phi(y))$. -/
theorem genError_comp_eq [MeasurableSpace Y] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {n : ℕ} (P_Y : Measure Y) (ℓ_tilde : W → R → ℝ) {φ : Y → R}
    (hφ : Measurable φ) (w : W) (y : Fin n → Y) :
    genError P_Y (fun w y ↦ ℓ_tilde w (φ y)) w y =
      genError (P_Y.map φ) ℓ_tilde w (fun i ↦ φ (y i)) := by
  rw [genError_def, genError_def, populationRisk_comp_eq P_Y ℓ_tilde hφ w, empiricalRisk_comp_eq]

/-- Loss-aware task-reduction information certificate (Corollary 4): for any standard Borel
learner $W$, $R_i = \phi(Y_i)$, and $I(W; X^n) \le \epsilon_n$,
$I(W; R^n) \le \min\{n H(R), n H(R \mid X) + \epsilon_n\}$. -/
theorem cor_task_reduction_info_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {n : ℕ} {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {φ : Y → R} (hφ : Measurable φ) {ε_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n) :
    (mutualInfoRV W_rv (fun ω i ↦ φ (Y_seq i ω)) P).toReal ≤
      min ((n : ℝ) * shannonEntropyReal (P_XY.snd.map φ))
        ((n : ℝ) * condEntropyReal ((P_XY.map (Prod.map id φ)).map Prod.swap) + ε_n) := by
  have hXR_iid : IsIIDSample (fun i ω ↦ (X_seq i ω, φ (Y_seq i ω))) P
      (P_XY.map (Prod.map id φ)) :=
    hXY.comp (fun i ↦ (hX i).prodMk (hY i)) (measurable_id.prodMap hφ)
  have hsnd : (P_XY.map (Prod.map id φ)).snd = P_XY.snd.map φ := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap hφ),
      Measure.map_map hφ measurable_snd]
    rfl
  rw [← hsnd]
  exact thm_main_info_le hW hX (fun i ↦ hφ.comp_aemeasurable (hY i)) hXR_iid hpriv

/-- Loss-aware task-reduction generalization bound (Corollary 4): for any standard Borel learner
$W$, when $\ell(w, y) = \widetilde{\ell}(w, \phi(y))$ with measurable $\widetilde{\ell}$ that is
$\sigma^2$-sub-Gaussian under $P_R = (P_{XY}.\mathrm{snd}).\mathrm{map}\; \phi$, selective privacy
$I(W; X^n) \le \epsilon_n$ implies
$|\mathbb{E}[\mathrm{gen}_{\ell}(W, Y^n)]| \le
\sqrt{2\sigma^2 \min\{H(R), H(R \mid X) + \epsilon_n / n\}}$. -/
theorem cor_task_reduction_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {n : ℕ} (hn : 0 < n) {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ_tilde : W → R → ℝ} {φ : Y → R} (hφ : Measurable φ)
    {σSq : ℝ≥0} {ε_n : ℝ} (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (hℓ : ∀ r : R, Measurable (fun w ↦ ℓ_tilde w r))
    (hsubG : IsSubgaussianLoss (P_XY.snd.map φ) ℓ_tilde σSq) :
    |∫ ω, genError P_XY.snd (fun w y ↦ ℓ_tilde w (φ y)) (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal (P_XY.snd.map φ))
          (condEntropyReal ((P_XY.map (Prod.map id φ)).map Prod.swap) + ε_n / (n : ℝ))) := by
  have hXR_iid : IsIIDSample (fun i ω ↦ (X_seq i ω, φ (Y_seq i ω))) P
      (P_XY.map (Prod.map id φ)) :=
    hXY.comp (fun i ↦ (hX i).prodMk (hY i)) (measurable_id.prodMap hφ)
  have hsnd : (P_XY.map (Prod.map id φ)).snd = P_XY.snd.map φ := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap hφ),
      Measure.map_map hφ measurable_snd]
    rfl
  have heq : (∫ ω, genError P_XY.snd (fun w y ↦ ℓ_tilde w (φ y)) (W_rv ω)
        (fun i ↦ Y_seq i ω) ∂P) =
      ∫ ω, genError (P_XY.map (Prod.map id φ)).snd ℓ_tilde (W_rv ω)
        (fun i ↦ φ (Y_seq i ω)) ∂P := by
    rw [hsnd]
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      genError_comp_eq P_XY.snd ℓ_tilde hφ (W_rv ω) (fun i ↦ Y_seq i ω))
  rw [heq, ← hsnd]
  have hsubG' : IsSubgaussianLoss (P_XY.map (Prod.map id φ)).snd ℓ_tilde σSq := by
    rwa [hsnd]
  exact thm_main_gen_le hn hW hX (fun i ↦ hφ.comp_aemeasurable (hY i)) hXR_iid hpriv hℓ hsubG'

/-- Coarsening a task random variable $Y$ by a deterministic map $\phi : Y \to R$ never increases
marginal Shannon entropy: $H(\phi(Y)) \le H(Y)$. -/
theorem shannonEntropyRVReal_comp_le_self
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    {φ : Y → R} (hφ : Measurable φ) :
    shannonEntropyRVReal (fun ω ↦ φ (Y_rv ω)) P ≤ shannonEntropyRVReal Y_rv P :=
  shannonEntropyRVReal_comp_le hY hφ

/-- Coarsening a task random variable $Y$ by a deterministic map $\phi : Y \to R$ never increases
conditional Shannon entropy given $X$: $H(\phi(Y) \mid X) \le H(Y \mid X)$. -/
theorem condEntropyRVReal_comp_left_le
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) {φ : Y → R} (hφ : Measurable φ) :
    condEntropyRVReal (fun ω ↦ φ (Y_rv ω)) X_rv P ≤ condEntropyRVReal Y_rv X_rv P := by
  have hφY : AEMeasurable (fun ω ↦ φ (Y_rv ω)) P := hφ.comp_aemeasurable hY
  have h1 := condEntropyRVReal_prod_left hY hφY hX
  have h2 := condEntropyRVReal_prod_left hφY hY hX
  have hswap : condEntropyRVReal (fun ω ↦ (φ (Y_rv ω), Y_rv ω)) X_rv P =
      condEntropyRVReal (fun ω ↦ (Y_rv ω, φ (Y_rv ω))) X_rv P := by
    change condEntropyRVReal
      (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y_rv ω, φ (Y_rv ω))) X_rv P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hY.prodMk hφY) hX
  have hdet : condEntropyRVReal (fun ω ↦ φ (Y_rv ω)) (fun ω ↦ (Y_rv ω, X_rv ω)) P = 0 := by
    change condEntropyRVReal ((φ ∘ Prod.fst) ∘ fun ω ↦ (Y_rv ω, X_rv ω))
      (fun ω ↦ (Y_rv ω, X_rv ω)) P = 0
    exact condEntropyRVReal_comp_self (hφ.comp measurable_fst) (hY.prodMk hX)
  linarith [condEntropyRVReal_nonneg Y_rv (fun ω ↦ (φ (Y_rv ω), X_rv ω)) P]

/-- Coarsening a task random variable $Y$ by $\phi : Y \to R$ never increases the
residual-information certificate:
$\mathsf{h}_\epsilon(X, \phi(Y)) \le \mathsf{h}_\epsilon(X, Y)$. -/
theorem residualInfoCertRV_comp_le
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) {φ : Y → R} (hφ : Measurable φ)
    (ε : ℝ) :
    residualInfoCertRV X_rv (fun ω ↦ φ (Y_rv ω)) P ε ≤ residualInfoCertRV X_rv Y_rv P ε := by
  rw [residualInfoCertRV_def, residualInfoCertRV_def]
  exact min_le_min (shannonEntropyRVReal_comp_le_self hY hφ)
    (by linarith [condEntropyRVReal_comp_left_le hX hY hφ])

/-- Measure-level coarsening inequality for the residual-information certificate under
$\mathrm{id} \times \phi$. -/
theorem residualInfoCert_map_prodMap_le
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] {φ : Y → R} (hφ : Measurable φ)
    (ε : ℝ) :
    residualInfoCert (P_XY.map (Prod.map id φ)) ε ≤ residualInfoCert P_XY ε := by
  have h1 := residualInfoCertRV_comp_le (X_rv := Prod.fst) (Y_rv := Prod.snd) (P := P_XY)
    measurable_fst.aemeasurable measurable_snd.aemeasurable hφ ε
  have hleft := residualInfoCertRV_eq (X_rv := Prod.fst) (Y_rv := fun ω : X × Y ↦ φ ω.2)
    (P := P_XY) measurable_fst.aemeasurable (hφ.comp_aemeasurable measurable_snd.aemeasurable) ε
  have hright := residualInfoCertRV_eq (X_rv := Prod.fst) (Y_rv := Prod.snd) (P := P_XY)
    measurable_fst.aemeasurable measurable_snd.aemeasurable ε
  rw [show P_XY.map (fun ω : X × Y ↦ (ω.1, ω.2)) = P_XY from Measure.map_id] at hright
  rw [hleft, hright] at h1
  exact h1

/-- Prediction error $p_e = \Pr_{(X, Y) \sim P_{XY}}[g(X) \ne Y]$ of a deterministic decoder
$g : X \to Y$ under a joint law $P_{XY}$ on $X \times Y$. -/
def predictionError [MeasurableSpace X] [MeasurableSpace Y]
    (P_XY : Measure (X × Y)) (g : X → Y) : ℝ :=
  P_XY.real {z : X × Y | g z.1 ≠ z.2}

/-- Definitional unfolding of `predictionError`. -/
theorem predictionError_def [MeasurableSpace X] [MeasurableSpace Y]
    (P_XY : Measure (X × Y)) (g : X → Y) :
    predictionError P_XY g = P_XY.real {z : X × Y | g z.1 ≠ z.2} := by
  unfold predictionError; rfl

/-- Fano conditional-entropy upper bound: for $|Y| = m \ge 2$ and any decoder $g : X \to Y$ with
prediction error $p_e = \Pr[g(X) \ne Y]$,
$H(Y \mid X) \le h_2(p_e) + p_e \log(m - 1)$. -/
theorem condEntropyReal_swap_le_fano
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card Y) (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY]
    (g : X → Y) :
    condEntropyReal (P_XY.map Prod.swap) ≤
      Real.binEntropy (predictionError P_XY g) +
        predictionError P_XY g * Real.log ((Fintype.card Y : ℝ) - 1) := by
  rw [predictionError_def]
  exact condEntropyRVReal_le_binEntropy_add_mul_log hcard (U := Prod.snd) (V := Prod.fst)
    (P := P_XY) measurable_snd.aemeasurable measurable_fst.aemeasurable (gHat := g)
    Measurable.of_discrete

/-- Predictability-based selective-privacy generalization bound (Corollary 5): for any standard
Borel learner $W$ under the assumptions of Theorem 1 with $|Y| = m \ge 2$, every decoder
$g : X \to Y$ with prediction error $p_e = \Pr[g(X) \ne Y]$ satisfies
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
\sqrt{2\sigma^2 \min\{H(Y), h_2(p_e) + p_e \log(m - 1) + \epsilon_n / n\}}$. -/
theorem cor_fano_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hcard : 2 ≤ Fintype.card Y) {n : ℕ} (hn : 0 < n)
    {W_rv : Ω → W} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)}
    [IsProbabilityMeasure P_XY] {ℓ : W → Y → ℝ} {σSq : ℝ≥0} {ε_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY)
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (hℓ : ∀ y : Y, Measurable (fun w ↦ ℓ w y))
    (hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq) (g : X → Y) :
    |∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (Real.binEntropy (predictionError P_XY g) +
            predictionError P_XY g * Real.log ((Fintype.card Y : ℝ) - 1) + ε_n / (n : ℝ))) := by
  let _ : Fintype X := Fintype.ofFinite X
  refine (thm_main_gen_le hn hW hX hY hXY hpriv hℓ hsubG).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact min_le_min_left _ (by linarith [condEntropyReal_swap_le_fano hcard P_XY g])

end TaskReductionAndFano

section BinaryIllustration
variable {Ω W : Type*} [MeasurableSpace Ω]

/-- Bernoulli probability measure on `Bool` with parameter $\theta \in [0, 1]$, assigning mass
$\theta$ to `true` and $1 - \theta$ to `false`. -/
def bernoulliBoolMeasure (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨θ, hθ₀, hθ₁⟩

/-- Definitional unfolding of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    bernoulliBoolMeasure θ hθ₀ hθ₁ =
      ProbabilityTheory.bernoulliMeasure true false ⟨θ, hθ₀, hθ₁⟩ := by
  unfold bernoulliBoolMeasure; rfl

/-- `bernoulliBoolMeasure θ hθ₀ hθ₁` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliBoolMeasure (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure θ hθ₀ hθ₁) := by
  rw [bernoulliBoolMeasure_def]; infer_instance

private lemma bernoulliBoolMeasure_apply_singleton (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (b : Bool) :
    bernoulliBoolMeasure θ hθ₀ hθ₁ {b} =
      if b then ENNReal.ofReal θ else ENNReal.ofReal (1 - θ) := by
  rw [bernoulliBoolMeasure_def]
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem ⟨θ, hθ₀, hθ₁⟩ (measurableSet_singleton false)
      (by simp) rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal, unitInterval.toNNReal,
      unitInterval.symm]
    congr 1; ext; exact (Real.coe_toNNReal _ (sub_nonneg.2 hθ₁)).symm
  · rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨θ, hθ₀, hθ₁⟩ (measurableSet_singleton true)
      rfl (by simp)]
    simp only [↓reduceIte, ENNReal.ofReal, unitInterval.toNNReal]
    congr 1; ext; exact (Real.coe_toNNReal _ hθ₀).symm

/-- The Shannon entropy of `bernoulliBoolMeasure θ hθ₀ hθ₁` equals `Real.binEntropy θ`. -/
@[simp, grind =]
theorem shannonEntropyReal_bernoulliBoolMeasure (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    shannonEntropyReal (bernoulliBoolMeasure θ hθ₀ hθ₁) = Real.binEntropy θ := by
  rw [bernoulliBoolMeasure_def, shannonEntropyReal_def, Fintype.sum_bool,
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨θ, hθ₀, hθ₁⟩ (measurableSet_singleton true)
      rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem ⟨θ, hθ₀, hθ₁⟩ (measurableSet_singleton false)
      (by simp) rfl]
  exact (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub θ).symm

/-- Binary symmetric joint task law $P_{XY}$ on $\mathrm{Bool} \times \mathrm{Bool}$ where
$X \sim \mathrm{Bernoulli}(1/2)$ is uniform on $\mathrm{Bool}$,
$N \sim \mathrm{Bernoulli}(\theta)$ is independent of $X$, and $Y = X \oplus N$. -/
def binarySymmetricJoint (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : Measure (Bool × Bool) :=
  (uniformBoolMeasure.prod (bernoulliBoolMeasure θ hθ₀ hθ₁)).map
    fun z ↦ (z.1, bne z.1 z.2)

/-- Definitional unfolding of `binarySymmetricJoint`. -/
theorem binarySymmetricJoint_def (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    binarySymmetricJoint θ hθ₀ hθ₁ =
      (uniformBoolMeasure.prod (bernoulliBoolMeasure θ hθ₀ hθ₁)).map
        fun z ↦ (z.1, bne z.1 z.2) := by
  unfold binarySymmetricJoint; rfl

/-- `binarySymmetricJoint θ hθ₀ hθ₁` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureBinarySymmetricJoint (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsProbabilityMeasure (binarySymmetricJoint θ hθ₀ hθ₁) := by
  rw [binarySymmetricJoint_def]; infer_instance

private def xorRightEquiv : Bool × Bool ≃ᵐ Bool × Bool :=
  ⟨{ toFun := fun z ↦ (z.1, bne z.1 z.2)
     invFun := fun z ↦ (z.1, bne z.1 z.2)
     left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
     right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl },
   Measurable.of_discrete, Measurable.of_discrete⟩

/-- The first marginal of `binarySymmetricJoint θ hθ₀ hθ₁` is the uniform distribution on
`Bool`. -/
@[simp, grind =]
theorem fst_binarySymmetricJoint (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (binarySymmetricJoint θ hθ₀ hθ₁).fst = uniformBoolMeasure := by
  rw [Measure.fst, binarySymmetricJoint_def,
    Measure.map_map measurable_fst Measurable.of_discrete,
    show (Prod.fst ∘ fun z : Bool × Bool ↦ (z.1, bne z.1 z.2)) = Prod.fst from rfl,
    ← Measure.fst, Measure.fst_prod]

private lemma binarySymmetricJoint_apply_singleton (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (x y : Bool) :
    binarySymmetricJoint θ hθ₀ hθ₁ {(x, y)} =
      2⁻¹ * (if bne x y then ENNReal.ofReal θ else ENNReal.ofReal (1 - θ)) := by
  rw [binarySymmetricJoint_def]
  change ((uniformBoolMeasure.prod (bernoulliBoolMeasure θ hθ₀ hθ₁)).map xorRightEquiv)
    {(x, y)} = _
  rw [Measure.map_apply xorRightEquiv.measurable (measurableSet_singleton (x, y)),
    show xorRightEquiv ⁻¹' ({(x, y)} : Set (Bool × Bool)) = {xorRightEquiv.symm (x, y)} by
      ext z; simp [xorRightEquiv.eq_symm_apply],
    show xorRightEquiv.symm (x, y) = (x, bne x y) from rfl,
    ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    bernoulliBoolMeasure_apply_singleton]

private lemma snd_binarySymmetricJoint_apply_singleton (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (y : Bool) :
    (binarySymmetricJoint θ hθ₀ hθ₁).snd {y} = 2⁻¹ := by
  have hadd : ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) = 1 := by
    rw [← ENNReal.ofReal_add hθ₀ (sub_nonneg.2 hθ₁), add_sub_cancel, ENNReal.ofReal_one]
  rw [Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set Bool) =
      ((Finset.univ ×ˢ ({y} : Finset Bool) : Finset (Bool × Bool)) : Set (Bool × Bool)) by
      ext ⟨x', y'⟩; cases x' <;> simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton, Fintype.sum_bool,
    binarySymmetricJoint_apply_singleton, binarySymmetricJoint_apply_singleton, ← mul_add]
  cases y
  · change 2⁻¹ * (ENNReal.ofReal θ + ENNReal.ofReal (1 - θ)) = 2⁻¹
    rw [hadd, mul_one]
  · change 2⁻¹ * (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) = 2⁻¹
    rw [add_comm, hadd, mul_one]

/-- In the binary symmetric task model $Y = X \oplus N$ with $X \sim \mathrm{Bernoulli}(1/2)$ and
$N \sim \mathrm{Bernoulli}(\theta)$, the task marginal entropy is $H(Y) = \log 2$. -/
@[simp, grind =]
theorem shannonEntropyReal_snd_binarySymmetricJoint (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    shannonEntropyReal (binarySymmetricJoint θ hθ₀ hθ₁).snd = Real.log 2 := by
  have h := (shannonEntropyReal_eq_log_card_iff (binarySymmetricJoint θ hθ₀ hθ₁).snd).2 fun y ↦ by
    rw [snd_binarySymmetricJoint_apply_singleton, Fintype.card_bool, Nat.cast_ofNat]
  rwa [Fintype.card_bool, Nat.cast_ofNat] at h

/-- In the binary symmetric task model $Y = X \oplus N$ with $X \sim \mathrm{Bernoulli}(1/2)$ and
$N \sim \mathrm{Bernoulli}(\theta)$, the conditional task entropy is
$H(Y \mid X) = h_2(\theta)$. -/
@[simp, grind =]
theorem condEntropyReal_swap_binarySymmetricJoint (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    condEntropyReal ((binarySymmetricJoint θ hθ₀ hθ₁).map Prod.swap) = Real.binEntropy θ := by
  have h1 := shannonEntropyReal_eq_fst_add_condEntropyReal_swap (binarySymmetricJoint θ hθ₀ hθ₁)
  have h2 : shannonEntropyReal (binarySymmetricJoint θ hθ₀ hθ₁) =
      shannonEntropyReal (uniformBoolMeasure.prod (bernoulliBoolMeasure θ hθ₀ hθ₁)) := by
    rw [binarySymmetricJoint_def]
    exact shannonEntropyReal_map_equiv xorRightEquiv _
  have h3 : shannonEntropyReal (uniformBoolMeasure.prod (bernoulliBoolMeasure θ hθ₀ hθ₁)) =
      shannonEntropyReal (bernoulliBoolMeasure θ hθ₀ hθ₁) +
        shannonEntropyReal uniformBoolMeasure := by
    rw [shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod]
  rw [h2, h3, fst_binarySymmetricJoint, shannonEntropyReal_bernoulliBoolMeasure] at h1
  linarith

/-- Binary illustration selective-privacy generalization bound: for any standard Borel learner $W$,
i.i.d. pairs $(X_i, Y_i)_{i=1}^n \sim (\mathrm{binarySymmetricJoint}\; \theta\; h\theta_0\;
h\theta_1)^{\otimes n}$, selective privacy $I(W; X^n) \le \epsilon_n$, and any measurable
$[0, 1]$-valued loss $\ell : W \to \mathrm{Bool} \to [0, 1]$,
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le \sqrt{\frac{1}{2} \min\{\log 2, h_2(\theta) +
\epsilon_n / n\}}$. -/
theorem binary_illustration_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {W_rv : Ω → W} {X_seq Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : W → Bool → ℝ} {ε_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P (binarySymmetricJoint θ hθ₀ hθ₁))
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (hℓ : ∀ y : Bool, Measurable (fun w ↦ ℓ w y))
    (hbnd : ∀ (w : W) (y : Bool), ℓ w y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, genError (binarySymmetricJoint θ hθ₀ hθ₁).snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((1 / 2 : ℝ) * min (Real.log 2) (Real.binEntropy θ + ε_n / (n : ℝ))) := by
  have hsubG : IsSubgaussianLoss (binarySymmetricJoint θ hθ₀ hθ₁).snd ℓ
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) :=
    isSubgaussianLoss_of_mem_Icc _ (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun w ↦ ae_of_all _ (hbnd w))
  refine (thm_main_gen_le hn hW hX hY hXY hpriv hℓ hsubG).trans_eq ?_
  rw [coe_subgaussianParam_Icc, shannonEntropyReal_snd_binarySymmetricJoint,
    condEntropyReal_swap_binarySymmetricJoint]
  congr 1; ring

/-- Binary illustration combined privacy and task-compression generalization bound for any standard
Borel learner $W$: adding a direct task budget $I(W; Y^n) \le \rho_n$ yields
$|\mathbb{E}[\mathrm{gen}(W, Y^n)]| \le
\sqrt{\frac{1}{2} \min\{\rho_n / n, \min\{\log 2, h_2(\theta) + \epsilon_n / n\}\}}$. -/
theorem binary_illustration_compression_gen_le
    [MeasurableSpace W] [StandardBorelSpace W]
    {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {W_rv : Ω → W} {X_seq Y_seq : Fin n → Ω → Bool}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : W → Bool → ℝ} {ε_n ρ_n : ℝ}
    (hW : AEMeasurable W_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    (hXY : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P (binarySymmetricJoint θ hθ₀ hθ₁))
    (hpriv : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n)
    (htask : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ρ_n)
    (hℓ : ∀ y : Bool, Measurable (fun w ↦ ℓ w y))
    (hbnd : ∀ (w : W) (y : Bool), ℓ w y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ ω, genError (binarySymmetricJoint θ hθ₀ hθ₁).snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((1 / 2 : ℝ) *
        min (ρ_n / (n : ℝ)) (min (Real.log 2) (Real.binEntropy θ + ε_n / (n : ℝ)))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsubG : IsSubgaussianLoss (binarySymmetricJoint θ hθ₀ hθ₁).snd ℓ
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) :=
    isSubgaussianLoss_of_mem_Icc _ (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun w ↦ ae_of_all _ (hbnd w))
  refine (thm_compression_gen_le hn hW hX hY hXY hpriv htask hℓ hsubG).trans_eq ?_
  rw [coe_subgaussianParam_Icc, shannonEntropyReal_snd_binarySymmetricJoint,
    condEntropyReal_swap_binarySymmetricJoint]
  have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log 2) = Real.log 2 := inv_mul_cancel_left₀ hn' _
  have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.binEntropy θ + ε_n) =
      Real.binEntropy θ + ε_n / (n : ℝ) := by field_simp
  have hmin : (n : ℝ)⁻¹ *
      min ρ_n (min ((n : ℝ) * Real.log 2) ((n : ℝ) * Real.binEntropy θ + ε_n)) =
    min (ρ_n / (n : ℝ)) (min (Real.log 2) (Real.binEntropy θ + ε_n / (n : ℝ))) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), h1, h2]
    simp only [div_eq_inv_mul]
  congr 1
  rw [show (2 * (((1 : ℝ) - 0) ^ 2 / 4) / (n : ℝ)) *
        min ρ_n (min ((n : ℝ) * Real.log 2) ((n : ℝ) * Real.binEntropy θ + ε_n)) =
      (1 / 2 : ℝ) * ((n : ℝ)⁻¹ *
        min ρ_n (min ((n : ℝ) * Real.log 2) ((n : ℝ) * Real.binEntropy θ + ε_n))) by ring,
    hmin]

/-- For $0 < \theta < 1/2$, the binary entropy function $h_2(\theta)$ has strictly positive
derivative $h_2'(\theta) = \log((1 - \theta)/\theta) > 0$. -/
theorem hasDerivAt_binEntropy_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    HasDerivAt Real.binEntropy (Real.log ((1 - θ) / θ)) θ ∧ 0 < Real.log ((1 - θ) / θ) := by
  have h1 : 0 < 1 - θ := by linarith
  have hderiv := Real.hasDerivAt_binEntropy hθ₀.ne' (by linarith)
  rw [← Real.log_div h1.ne' hθ₀.ne'] at hderiv
  exact ⟨hderiv, Real.log_pos ((one_lt_div hθ₀).2 (by linarith))⟩

/-- The binary entropy function $h_2(\theta)$ is strictly increasing on $[0, 1/2]$. -/
theorem strictMonoOn_binEntropy_Icc :
    StrictMonoOn Real.binEntropy (Set.Icc 0 (1 / 2)) := by
  simpa only [one_div] using Real.binEntropy_strictMonoOn

end BinaryIllustration

section NonvacuityWitness

/-- Joint non-vacuity witness for the main selective-privacy generalization theorems on a
continuous standard Borel hypothesis space $W = \mathbb{R}$, sample size $n = 2$, binary symmetric
source $P_{XY} = \mathrm{binarySymmetricJoint}(1/4)$ with $0 < H(Y \mid X) < H(Y)$, non-constant
measurable $[0, 1]$-loss, and sample-dependent learner $W : (\mathrm{Fin}\; 2 \to
\mathrm{Bool} \times \mathrm{Bool}) \to \mathbb{R}$. All hypotheses and conclusions of
`thm_main_gen_le`, `thm_compression_gen_le`, `thm_individual_gen_le`,
`binary_illustration_gen_le`, and `cor_fano_gen_le` hold simultaneously. -/
theorem main_theorems_nonvacuity_witness :
    let P_XY : Measure (Bool × Bool) := binarySymmetricJoint (1 / 4) (by norm_num) (by norm_num)
    let P : Measure (Fin 2 → Bool × Bool) := Measure.pi (fun _ : Fin 2 ↦ P_XY)
    let X_seq : Fin 2 → (Fin 2 → Bool × Bool) → Bool := fun i ω ↦ (ω i).1
    let Y_seq : Fin 2 → (Fin 2 → Bool × Bool) → Bool := fun i ω ↦ (ω i).2
    let W_rv : (Fin 2 → Bool × Bool) → ℝ := fun ω ↦ if (ω 0).2 then 1 else -1
    let ℓ : ℝ → Bool → ℝ :=
      fun w y ↦ if y then (if 0 ≤ w then 0 else 1) else (if 0 ≤ w then 1 else 0)
    let ε_n : ℝ := Real.log 2 - Real.binEntropy (1 / 4)
    let ρ_n : ℝ := Real.log 2
    let ε_coord : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.log 2 - Real.binEntropy (1 / 4) else 0
    let σSq : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    (0 < condEntropyReal (P_XY.map Prod.swap) ∧
      condEntropyReal (P_XY.map Prod.swap) < shannonEntropyReal P_XY.snd) ∧
    (∃ ω₁ ω₂, W_rv ω₁ ≠ W_rv ω₂) ∧
    (∃ w₁ w₂ y, ℓ w₁ y ≠ ℓ w₂ y) ∧
    AEMeasurable W_rv P ∧
    (∀ i : Fin 2, AEMeasurable (X_seq i) P) ∧
    (∀ i : Fin 2, AEMeasurable (Y_seq i) P) ∧
    IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY ∧
    IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n ∧
    (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ρ_n ∧
    (∀ i : Fin 2, (mutualInfoRV W_rv (X_seq i) P).toReal ≤ ε_coord i) ∧
    (∀ y : Bool, Measurable (fun w ↦ ℓ w y)) ∧
    (∀ (w : ℝ) (y : Bool), ℓ w y ∈ Set.Icc (0 : ℝ) 1) ∧
    IsSubgaussianLoss P_XY.snd ℓ σSq ∧
    (|∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (condEntropyReal (P_XY.map Prod.swap) + ε_n / (2 : ℝ)))) ∧
    (|∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((2 * (σSq : ℝ) / (2 : ℝ)) *
        min ρ_n (min ((2 : ℝ) * shannonEntropyReal P_XY.snd)
          ((2 : ℝ) * condEntropyReal (P_XY.map Prod.swap) + ε_n)))) ∧
    (|∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        Real.sqrt (2 * (σSq : ℝ) *
          min (shannonEntropyReal P_XY.snd)
            (condEntropyReal (P_XY.map Prod.swap) + ε_coord i))) ∧
    (|∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt ((1 / 2 : ℝ) *
        min (Real.log 2) (Real.binEntropy (1 / 4) + ε_n / (2 : ℝ)))) ∧
    (|∫ ω, genError P_XY.snd ℓ (W_rv ω) (fun i ↦ Y_seq i ω) ∂P| ≤
      Real.sqrt (2 * (σSq : ℝ) *
        min (shannonEntropyReal P_XY.snd)
          (Real.binEntropy (predictionError P_XY id) +
            predictionError P_XY id * Real.log ((Fintype.card Bool : ℝ) - 1) +
            ε_n / (2 : ℝ)))) := by
  intro P_XY P X_seq Y_seq W_rv ℓ ε_n ρ_n ε_coord σSq
  have hXY_prob : IsProbabilityMeasure P_XY := inferInstance
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hW_ae : AEMeasurable W_rv P := Measurable.of_discrete.aemeasurable
  have hX_ae : ∀ i : Fin 2, AEMeasurable (X_seq i) P := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hY_ae : ∀ i : Fin 2, AEMeasurable (Y_seq i) P := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hXY_iid : IsIIDSample (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P P_XY :=
    (isIIDSample_iff _ _ _).2
      ⟨iIndepFun_pi (fun _ ↦ aemeasurable_id),
       fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ P_XY) i).map_eq⟩
  have hent_strict : 0 < condEntropyReal (P_XY.map Prod.swap) ∧
      condEntropyReal (P_XY.map Prod.swap) < shannonEntropyReal P_XY.snd := by
    rw [condEntropyReal_swap_binarySymmetricJoint, shannonEntropyReal_snd_binarySymmetricJoint]
    have h0 : (0 : ℝ) = Real.binEntropy 0 := by simp
    have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      norm_num [Real.negMulLog]
      rw [one_div, Real.log_inv]
      ring
    refine ⟨?_, ?_⟩
    · rw [h0]
      exact strictMonoOn_binEntropy_Icc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    · rw [← hhalf]
      exact strictMonoOn_binEntropy_Icc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hW_nonconst : ∃ ω₁ ω₂, W_rv ω₁ ≠ W_rv ω₂ :=
    ⟨fun _ ↦ (false, true), fun _ ↦ (false, false), by norm_num [W_rv]⟩
  have hℓ_nonconst : ∃ w₁ w₂ y, ℓ w₁ y ≠ ℓ w₂ y :=
    ⟨1, -1, true, by norm_num [ℓ]⟩
  have hℓ_meas : ∀ y : Bool, Measurable (fun w ↦ ℓ w y) := fun y ↦ by
    cases y
    · change Measurable (fun w : ℝ ↦ if 0 ≤ w then (1 : ℝ) else 0)
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · change Measurable (fun w : ℝ ↦ if 0 ≤ w then (0 : ℝ) else 1)
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hℓ_bnd : ∀ (w : ℝ) (y : Bool), ℓ w y ∈ Set.Icc (0 : ℝ) 1 := fun w y ↦ by
    cases y <;> dsimp only [ℓ] <;> split_ifs <;> norm_num
  have hsubG : IsSubgaussianLoss P_XY.snd ℓ σSq :=
    isSubgaussianLoss_of_mem_Icc _ (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun w ↦ ae_of_all _ (hℓ_bnd w))
  have hind_01 : (fun ω : Fin 2 → Bool × Bool ↦ ω 0) ⟂ᵢ[P] (fun ω ↦ ω 1) :=
    hXY_iid.iIndepFun.indepFun (by decide : (0 : Fin 2) ≠ 1)
  let gW : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hgW : Measurable gW := Measurable.of_discrete
  have hI0_eq : (mutualInfoRV (Y_seq 0) (X_seq 0) P).toReal = ε_n := by
    rw [mutualInfoRV_comm (hY_ae 0) (hX_ae 0), mutualInfoRV_def]
    have hmap0 : P.map (fun ω ↦ (X_seq 0 ω, Y_seq 0 ω)) = P_XY := hXY_iid.map_eq 0
    rw [hmap0, toReal_mutualInfo_eq_snd_sub_condEntropyReal_swap,
      shannonEntropyReal_snd_binarySymmetricJoint, condEntropyReal_swap_binarySymmetricJoint]
  have hpriv_block : IsSelectivelyPrivate W_rv (fun ω i ↦ X_seq i ω) P ε_n := by
    rw [isSelectivelyPrivate_iff]
    have h1 : mutualInfoRV W_rv (fun ω i ↦ X_seq i ω) P ≤
        mutualInfoRV (Y_seq 0) (fun ω i ↦ X_seq i ω) P :=
      mutualInfoRV_comp_le (hY_ae 0) (AEMeasurable.of_eval hX_ae) hgW measurable_id
    let pairToFin : Bool × Bool → (Fin 2 → Bool) := fun p i ↦ if i = 0 then p.2 else p.1
    have hpair_eq : (fun ω i ↦ X_seq i ω) = pairToFin ∘ (fun ω ↦ (X_seq 1 ω, X_seq 0 ω)) := by
      funext ω i; fin_cases i <;> rfl
    have h2 : mutualInfoRV (Y_seq 0) (fun ω i ↦ X_seq i ω) P ≤
        mutualInfoRV (Y_seq 0) (fun ω ↦ (X_seq 1 ω, X_seq 0 ω)) P := by
      rw [hpair_eq]
      exact mutualInfoRV_comp_le (hY_ae 0) ((hX_ae 1).prodMk (hX_ae 0)) measurable_id
        Measurable.of_discrete
    have hind_X1 : X_seq 1 ⟂ᵢ[P] (fun ω ↦ (Y_seq 0 ω, X_seq 0 ω)) :=
      hind_01.symm.comp measurable_fst measurable_swap
    have hcond0 : condMutualInfoRV (Y_seq 0) (X_seq 1) (X_seq 0) P = 0 := by
      rw [condMutualInfoRV_comm (hY_ae 0) (hX_ae 1) (hX_ae 0)]
      exact condMutualInfoRV_eq_zero_of_indepFun (hX_ae 1) (hY_ae 0) (hX_ae 0) hind_X1
    have h3 : mutualInfoRV (Y_seq 0) (fun ω ↦ (X_seq 1 ω, X_seq 0 ω)) P =
        mutualInfoRV (Y_seq 0) (X_seq 0) P := by
      rw [mutualInfoRV_prod_right_eq_add (hY_ae 0) (hX_ae 1) (hX_ae 0), hcond0, add_zero]
    have hle : mutualInfoRV W_rv (fun ω i ↦ X_seq i ω) P ≤
        mutualInfoRV (Y_seq 0) (X_seq 0) P := h1.trans (h2.trans_eq h3)
    have hfin : mutualInfoRV (Y_seq 0) (X_seq 0) P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype (Y_seq 0) (X_seq 0) P
    exact ⟨ne_top_of_le_ne_top hfin hle, (ENNReal.toReal_mono hfin hle).trans_eq hI0_eq⟩
  have htask_block : (mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤ ρ_n := by
    have h1 : mutualInfoRV W_rv (fun ω i ↦ Y_seq i ω) P ≤
        mutualInfoRV (Y_seq 0) (fun ω i ↦ Y_seq i ω) P :=
      mutualInfoRV_comp_le (hY_ae 0) (AEMeasurable.of_eval hY_ae) hgW measurable_id
    have hfin : mutualInfoRV (Y_seq 0) (fun ω i ↦ Y_seq i ω) P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype (Y_seq 0) (fun ω i ↦ Y_seq i ω) P
    have h2 : (mutualInfoRV (Y_seq 0) (fun ω i ↦ Y_seq i ω) P).toReal ≤
        shannonEntropyRVReal (Y_seq 0) P := by
      rw [mutualInfoRV_comm (hY_ae 0) (AEMeasurable.of_eval hY_ae)]
      exact toReal_mutualInfoRV_le_shannonEntropyRVReal_right (AEMeasurable.of_eval hY_ae)
        (hY_ae 0)
    have hH0 : shannonEntropyRVReal (Y_seq 0) P = ρ_n := by
      rw [shannonEntropyRVReal_def,
        (hXY_iid.snd (fun i ↦ (hX_ae i).prodMk (hY_ae i))).map_eq 0,
        shannonEntropyReal_snd_binarySymmetricJoint]
    exact ((ENNReal.toReal_mono hfin h1).trans h2).trans_eq hH0
  have hpriv_coord : ∀ i : Fin 2, (mutualInfoRV W_rv (X_seq i) P).toReal ≤ ε_coord i := fun i ↦ by
    fin_cases i
    · change (mutualInfoRV W_rv (X_seq 0) P).toReal ≤ ε_n
      have hle : mutualInfoRV W_rv (X_seq 0) P ≤ mutualInfoRV (Y_seq 0) (X_seq 0) P :=
        mutualInfoRV_comp_le (hY_ae 0) (hX_ae 0) hgW measurable_id
      have hfin : mutualInfoRV (Y_seq 0) (X_seq 0) P ≠ ∞ :=
        mutualInfoRV_ne_top_of_fintype (Y_seq 0) (X_seq 0) P
      exact (ENNReal.toReal_mono hfin hle).trans_eq hI0_eq
    · change (mutualInfoRV W_rv (X_seq 1) P).toReal ≤ 0
      have hind_W1 : W_rv ⟂ᵢ[P] X_seq 1 :=
        hind_01.comp (hgW.comp measurable_snd) measurable_fst
      rw [(mutualInfoRV_eq_zero_iff_indepFun hW_ae (hX_ae 1)).2 hind_W1, ENNReal.toReal_zero]
  have hmain := thm_main_gen_le (by omega : 0 < 2) hW_ae hX_ae hY_ae hXY_iid hpriv_block hℓ_meas
    hsubG
  have hcomp := thm_compression_gen_le (by omega : 0 < 2) hW_ae hX_ae hY_ae hXY_iid hpriv_block
    htask_block hℓ_meas hsubG
  have hindiv := thm_individual_gen_le (by omega : 0 < 2) hW_ae hX_ae hY_ae
    (fun i ↦ hXY_iid.map_eq i) hpriv_coord hℓ_meas hsubG
  have hbin := binary_illustration_gen_le (by omega : 0 < 2) (by norm_num) (by norm_num)
    hW_ae hX_ae hY_ae hXY_iid hpriv_block hℓ_meas hℓ_bnd
  have hfano := cor_fano_gen_le (by simp : 2 ≤ Fintype.card Bool) (by omega : 0 < 2)
    hW_ae hX_ae hY_ae hXY_iid hpriv_block hℓ_meas hsubG id
  exact ⟨hent_strict, hW_nonconst, hℓ_nonconst, hW_ae, hX_ae, hY_ae, hXY_iid, hpriv_block,
    htask_block, hpriv_coord, hℓ_meas, hℓ_bnd, hsubG, hmain, hcomp, hindiv, hbin, hfano⟩

end NonvacuityWitness

end Papers.arxiv_2610_15847

end
