module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Conformal.PinballLoss
public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import TauCeti.Probability.Cdf

/-!
# Preliminaries, Pinball Loss, Patching, and `BatchGCP`

This module formalizes the foundational probability kernels, quantile and $\rho$-Lipschitz score
conditions, pinball risk (`ProbabilityTheory.pinballLoss`), marginal quantile consistency, region
patching, and the `BatchGCP` convex optimization model class from *Batch Multivalid Conformal
Prediction* (`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.predictionSet`: conformal prediction set
  $\mathcal{T}^f(x) = \{y \mid s(x, y) \le f(x)\}$ aliasing
  `Statistics.conformalPredictionSetReal`.
* `Papers.arxiv_2209_15145.scoreKernel`: conditional nonconformity score kernel
  $\mathcal{S}(x)$ induced by a conditional label kernel and score
  $s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$.
* `Papers.arxiv_2209_15145.IsScoreQuantile`,
  `Papers.arxiv_2209_15145.IsCondScoreQuantile`: marginal and conditional $q$-quantiles.
* `Papers.arxiv_2209_15145.IsLipschitzCondScore`,
  `Papers.arxiv_2209_15145.IsLipschitzScoreKernel`,
  `Papers.arxiv_2209_15145.IsLipschitzShiftedScore`: $\rho$-Lipschitz score distributions.
* `Papers.arxiv_2209_15145.pinballRisk`: expected pinball loss
  $PB^{\mathcal{S}}_q(f)$ built over canonical `ProbabilityTheory.pinballLoss`.
* `Papers.arxiv_2209_15145.marginalQuantileError`,
  `Papers.arxiv_2209_15145.IsMarginalQuantileConsistent`: marginal quantile consistency error.
* `Papers.arxiv_2209_15145.patchModel`, `Papers.arxiv_2209_15145.levelGroupSet`:
  region-restricted threshold shift $\mathrm{Patch}(f, B, \Delta)$ and level-group buckets.
* `Papers.arxiv_2209_15145.gcpModel`, `Papers.arxiv_2209_15145.IsBatchGCPSolution`: linear
  group-offset model class and `BatchGCP` optimization problem.

## Source correspondence

* Preliminaries (`main.tex`, lines 245--286):
  `predictionSet`, `scoreKernel`, `IsScoreQuantile`, `IsCondScoreQuantile`,
  `IsLipschitzCondScore`, `IsLipschitzScoreKernel`.
* Algorithmic Preliminaries (`main.tex`, lines 340--428):
  `ProbabilityTheory.pinballLoss`, `pinballRisk`, `marginalQuantileError`,
  `HasMarginalQuantileError`, `IsMarginalQuantileConsistent`, `patchModel`.
* `BatchGCP` (`alg:simplegroupquantileconditional`, `main.tex`, lines 503--515):
  `gcpModel`, `IsBatchGCPSolution`.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Conformal prediction sets and conditional nonconformity score kernels -/

section PredictionSet

variable {𝒳 𝒴 : Type*}

/-- The conformal prediction set $\{y \in \mathcal{Y} \mid s(x, y) \le f(x)\}$ induced by a
nonconformity score $s : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$ and threshold predictor
$f : \mathcal{X} \to \mathbb{R}$ at feature $x \in \mathcal{X}$, defined as an abbreviation of
canonical `Statistics.conformalPredictionSetReal`. -/
abbrev predictionSet (s : 𝒳 × 𝒴 → ℝ) (f : 𝒳 → ℝ) (x : 𝒳) : Set 𝒴 :=
  Statistics.conformalPredictionSetReal Set.univ (Function.curry s) (f x) x

theorem predictionSet_def (s : 𝒳 × 𝒴 → ℝ) (f : 𝒳 → ℝ) (x : 𝒳) :
    predictionSet s f x = {y : 𝒴 | s (x, y) ≤ f x} := by
  ext y
  simp [Statistics.mem_conformalPredictionSetReal_iff]

theorem mem_predictionSet_iff {s : 𝒳 × 𝒴 → ℝ} {f : 𝒳 → ℝ} {x : 𝒳} {y : 𝒴} :
    y ∈ predictionSet s f x ↔ s (x, y) ≤ f x := by
  simp [Statistics.mem_conformalPredictionSetReal_iff]

end PredictionSet

section ScoreKernel

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The conditional nonconformity score kernel $\mathcal{S}(x)$ pushing the conditional label
kernel $\kappa_{\mathcal{Y}}(x)$ forward along $y \mapsto s(x, y)$. -/
noncomputable def scoreKernel (κ𝒴 : Kernel 𝒳 𝒴) (s : 𝒳 × 𝒴 → ℝ) : Kernel 𝒳 ℝ :=
  (Kernel.id ×ₖ κ𝒴).map s

theorem scoreKernel_def (κ𝒴 : Kernel 𝒳 𝒴) (s : 𝒳 × 𝒴 → ℝ) :
    scoreKernel κ𝒴 s = (Kernel.id ×ₖ κ𝒴).map s := by
  rfl

/-- When `κ𝒴` is a Markov kernel and `s` is measurable, `scoreKernel κ𝒴 s` is a Markov kernel. -/
theorem isMarkovKernel_scoreKernel (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) : IsMarkovKernel (scoreKernel κ𝒴 s) := by
  rw [scoreKernel_def]
  exact Kernel.IsMarkovKernel.map (Kernel.id ×ₖ κ𝒴) hs

/-- `scoreKernel κ𝒴 s` is always an s-finite kernel. -/
instance instIsSFiniteKernelScoreKernel (κ𝒴 : Kernel 𝒳 𝒴) (s : 𝒳 × 𝒴 → ℝ) :
    IsSFiniteKernel (scoreKernel κ𝒴 s) := by
  rw [scoreKernel_def]
  exact Kernel.IsSFiniteKernel.map (Kernel.id ×ₖ κ𝒴) s

/-- `scoreKernel κ𝒴 s` is s-finite. -/
theorem isSFiniteKernel_scoreKernel (κ𝒴 : Kernel 𝒳 𝒴) (s : 𝒳 × 𝒴 → ℝ) :
    IsSFiniteKernel (scoreKernel κ𝒴 s) :=
  inferInstance

/-- Applying `scoreKernel` at feature `x` pushes `κ𝒴 x` forward along `y ↦ s (x, y)`. -/
theorem scoreKernel_apply (κ𝒴 : Kernel 𝒳 𝒴) [IsSFiniteKernel κ𝒴]
    {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) (x : 𝒳) :
    scoreKernel κ𝒴 s x = (κ𝒴 x).map (fun y ↦ s (x, y)) := by
  rw [scoreKernel_def, Kernel.map_apply _ hs, Kernel.prod_apply]
  ext A hA
  have hsx : Measurable (fun y : 𝒴 ↦ s (x, y)) := hs.comp measurable_prodMk_left
  have hm_sec : Measurable (fun x₁ : 𝒳 ↦ (κ𝒴 x) (Prod.mk x₁ ⁻¹' (s ⁻¹' A))) :=
    measurable_measure_prodMk_left (hs hA)
  rw [Measure.map_apply hs hA, Measure.map_apply hsx hA, Measure.prod_apply (hs hA),
    Kernel.id_apply, lintegral_dirac' x hm_sec]
  rfl

/-- The joint feature-score distribution $\mu_{\mathcal{X}} \otimes_m \mathcal{S}$ equals the
pushforward of $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{Y}}$ under
$(x, y) \mapsto (x, s(x, y))$. -/
theorem compProd_scoreKernel_eq_map (μ𝒳 : Measure 𝒳) [SFinite μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsSFiniteKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s) :
    μ𝒳 ⊗ₘ scoreKernel κ𝒴 s = (μ𝒳 ⊗ₘ κ𝒴).map (fun z : 𝒳 × 𝒴 ↦ (z.1, s z)) := by
  have hmeas_pair : Measurable (fun z : 𝒳 × 𝒴 ↦ (z.1, s z)) :=
    measurable_fst.prodMk hs
  ext E hE
  rw [Measure.compProd_apply hE, Measure.map_apply hmeas_pair hE,
    Measure.compProd_apply (hmeas_pair hE)]
  refine lintegral_congr fun x ↦ ?_
  have hsx : Measurable (fun y : 𝒴 ↦ s (x, y)) := hs.comp measurable_prodMk_left
  rw [scoreKernel_apply κ𝒴 hs x, Measure.map_apply hsx (measurable_prodMk_left hE)]
  rfl

/-- Conditional coverage of `predictionSet s f` on a feature event `B` under `μ𝒳 ⊗ₘ κ𝒴` equals the
conditional score CDF event `{p | p.2 ≤ f p.1}` under `μ𝒳 ⊗ₘ scoreKernel κ𝒴 s`. -/
theorem cond_predictionSet_eq_cond_score (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    (κ𝒴 : Kernel 𝒳 𝒴) [IsMarkovKernel κ𝒴] {s : 𝒳 × 𝒴 → ℝ} (hs : Measurable s)
    {f : 𝒳 → ℝ} (hf : Measurable f) {B : Set 𝒳} (hB : MeasurableSet B) :
    ((μ𝒳 ⊗ₘ κ𝒴)[|B ×ˢ Set.univ]).real {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s f z.1} =
      ((μ𝒳 ⊗ₘ scoreKernel κ𝒴 s)[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} := by
  have hmap := compProd_scoreKernel_eq_map μ𝒳 κ𝒴 hs
  have hmeas_pair : Measurable (fun z : 𝒳 × 𝒴 ↦ (z.1, s z)) := measurable_fst.prodMk hs
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ f p.1} :=
    measurableSet_le measurable_snd (hf.comp measurable_fst)
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hB_prodY : MeasurableSet (B ×ˢ (Set.univ : Set 𝒴)) := hB.prod MeasurableSet.univ
  simp only [Measure.real, ProbabilityTheory.cond_apply hB_prod,
    ProbabilityTheory.cond_apply hB_prodY, hmap]
  have hpreB : (fun z : 𝒳 × 𝒴 ↦ (z.1, s z)) ⁻¹' (B ×ˢ (Set.univ : Set ℝ)) =
      B ×ˢ (Set.univ : Set 𝒴) := by
    ext ⟨x, y⟩; simp
  have hpreI : (fun z : 𝒳 × 𝒴 ↦ (z.1, s z)) ⁻¹'
      ((B ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ f p.1}) =
      (B ×ˢ (Set.univ : Set 𝒴)) ∩ {z : 𝒳 × 𝒴 | z.2 ∈ predictionSet s f z.1} := by
    ext ⟨x, y⟩; simp
  rw [Measure.map_apply hmeas_pair hB_prod, Measure.map_apply hmeas_pair (hB_prod.inter hE),
    hpreB, hpreI]

end ScoreKernel

/-! ### Quantiles and $\rho$-Lipschitz nonconformity score distributions -/

section QuantilesAndLipschitz

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A threshold $\tau \in \mathbb{R}$ is a marginal $q$-quantile of a joint feature-score
distribution $\mathcal{S}$ on $\mathcal{X} \times \mathbb{R}$ if
$\mathcal{S}(\{(x, s) \mid s \le \tau\}) = q$. -/
def IsScoreQuantile (𝒮 : Measure (𝒳 × ℝ)) (q τ : ℝ) : Prop :=
  𝒮.real {p : 𝒳 × ℝ | p.2 ≤ τ} = q

theorem isScoreQuantile_def (𝒮 : Measure (𝒳 × ℝ)) (q τ : ℝ) :
    IsScoreQuantile 𝒮 q τ = (𝒮.real {p : 𝒳 × ℝ | p.2 ≤ τ} = q) := by
  rfl

@[simp]
theorem isScoreQuantile_iff {𝒮 : Measure (𝒳 × ℝ)} {q τ : ℝ} :
    IsScoreQuantile 𝒮 q τ ↔ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ τ} = q := by
  rfl

/-- A threshold $\tau \in \mathbb{R}$ is a $q$-quantile of a 1D conditional score distribution
$\nu$ on $\mathbb{R}$ if $\nu((-\infty, \tau]) = q$. -/
def IsCondScoreQuantile (ν : Measure ℝ) (q τ : ℝ) : Prop :=
  ν.real (Set.Iic τ) = q

theorem isCondScoreQuantile_def (ν : Measure ℝ) (q τ : ℝ) :
    IsCondScoreQuantile ν q τ = (ν.real (Set.Iic τ) = q) := by
  rfl

@[simp]
theorem isCondScoreQuantile_iff {ν : Measure ℝ} {q τ : ℝ} :
    IsCondScoreQuantile ν q τ ↔ ν.real (Set.Iic τ) = q := by
  rfl

/-- A 1D score distribution $\nu$ on $\mathbb{R}$ is $\rho$-Lipschitz on $[0, 1]$ if
$\nu((-\infty, \tau']) - \nu((-\infty, \tau]) \le \rho (\tau' - \tau)$ whenever
$0 \le \tau \le \tau' \le 1$. -/
def IsLipschitzCondScore (ν : Measure ℝ) (ρ : ℝ) : Prop :=
  ∀ ⦃τ τ' : ℝ⦄, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 →
    ν.real (Set.Iic τ') - ν.real (Set.Iic τ) ≤ ρ * (τ' - τ)

theorem isLipschitzCondScore_def (ν : Measure ℝ) (ρ : ℝ) :
    IsLipschitzCondScore ν ρ =
      (∀ ⦃τ τ' : ℝ⦄, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 →
        ν.real (Set.Iic τ') - ν.real (Set.Iic τ) ≤ ρ * (τ' - τ)) := by
  rfl

@[simp]
theorem isLipschitzCondScore_iff {ν : Measure ℝ} {ρ : ℝ} :
    IsLipschitzCondScore ν ρ ↔
      ∀ ⦃τ τ' : ℝ⦄, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 →
        ν.real (Set.Iic τ') - ν.real (Set.Iic τ) ≤ ρ * (τ' - τ) := by
  rfl

/-- A conditional nonconformity score kernel $\kappa_{\mathcal{S}}$ is $\rho$-Lipschitz if every
conditional distribution $\kappa_{\mathcal{S}}(x)$ is $\rho$-Lipschitz on $[0, 1]$. -/
def IsLipschitzScoreKernel (κ𝒮 : Kernel 𝒳 ℝ) (ρ : ℝ) : Prop :=
  ∀ x : 𝒳, IsLipschitzCondScore (κ𝒮 x) ρ

theorem isLipschitzScoreKernel_def (κ𝒮 : Kernel 𝒳 ℝ) (ρ : ℝ) :
    IsLipschitzScoreKernel κ𝒮 ρ = ∀ x : 𝒳, IsLipschitzCondScore (κ𝒮 x) ρ := by
  rfl

@[simp]
theorem isLipschitzScoreKernel_iff {κ𝒮 : Kernel 𝒳 ℝ} {ρ : ℝ} :
    IsLipschitzScoreKernel κ𝒮 ρ ↔ ∀ x : 𝒳, IsLipschitzCondScore (κ𝒮 x) ρ := by
  rfl

/-- Standing regularity of a conditional nonconformity score kernel $\kappa_{\mathcal{S}}$:
each $\kappa_{\mathcal{S}}(x)$ is atomless (continuous CDF) and supported on $[0, 1]$. -/
structure IsContinuousUnitScoreKernel (κ𝒮 : Kernel 𝒳 ℝ) : Prop where
  /-- Each conditional score distribution has no point masses. -/
  nullSingleton : ∀ x : 𝒳, NullSingletonClass (κ𝒮 x)
  /-- Scores lie in $[0, 1]$ almost surely under every $\kappa_{\mathcal{S}}(x)$. -/
  supp_Icc : ∀ x : 𝒳, κ𝒮 x (Set.Icc (0 : ℝ) 1)ᶜ = 0

/-- A joint feature-score distribution $\mathcal{S}$ has $\rho$-Lipschitz shifted score CDF if for
every measurable model $f : \mathcal{X} \to \mathbb{R}$ and all $\tau \le \tau'$,
$\mathcal{S}(s \le f(x) + \tau') - \mathcal{S}(s \le f(x) + \tau) \le \rho(\tau' - \tau)$. -/
def IsLipschitzShiftedScore (𝒮 : Measure (𝒳 × ℝ)) (ρ : ℝ) : Prop :=
  ∀ ⦃f : 𝒳 → ℝ⦄, Measurable f → ∀ ⦃τ τ' : ℝ⦄, τ ≤ τ' →
    𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} ≤
      ρ * (τ' - τ)

theorem isLipschitzShiftedScore_def (𝒮 : Measure (𝒳 × ℝ)) (ρ : ℝ) :
    IsLipschitzShiftedScore 𝒮 ρ =
      (∀ ⦃f : 𝒳 → ℝ⦄, Measurable f → ∀ ⦃τ τ' : ℝ⦄, τ ≤ τ' →
        𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} ≤
          ρ * (τ' - τ)) := by
  rfl

@[simp]
theorem isLipschitzShiftedScore_iff {𝒮 : Measure (𝒳 × ℝ)} {ρ : ℝ} :
    IsLipschitzShiftedScore 𝒮 ρ ↔
      ∀ ⦃f : 𝒳 → ℝ⦄, Measurable f → ∀ ⦃τ τ' : ℝ⦄, τ ≤ τ' →
        𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} ≤
          ρ * (τ' - τ) := by
  rfl

/-- An atomless measure supported on $[0, 1]$ assigns measure $0$ to $(-\infty, \tau]$ for
$\tau \le 0$. -/
theorem unit_score_Iic_of_le_zero {ν : Measure ℝ}
    [NullSingletonClass ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (hτ : τ ≤ 0) :
    ν.real (Set.Iic τ) = 0 := by
  have hsub : Set.Iic τ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {(0 : ℝ)} := by
    intro s hs
    by_cases hs0 : s = 0
    · exact Or.inr (Set.mem_singleton_iff.mpr hs0)
    · left
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (lt_of_le_of_ne (Set.mem_Iic.mp hs |>.trans hτ) hs0)
  have h0 : ν (Set.Iic τ) = 0 :=
    measure_mono_null hsub (measure_union_null hsupp (measure_singleton 0))
  simp [Measure.real, h0]

/-- A probability measure supported on $[0, 1]$ assigns probability $1$ to $(-\infty, \tau]$ for
$1 \le \tau$. -/
theorem unit_score_Iic_of_one_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (hτ : 1 ≤ τ) :
    ν.real (Set.Iic τ) = 1 := by
  have hsub : (Set.Iic τ)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Icc, not_le, not_and_or] at hs ⊢
    exact Or.inr (lt_of_le_of_lt hτ hs)
  have hc : ν (Set.Iic τ)ᶜ = 0 := measure_mono_null hsub hsupp
  have huniv : ν (Set.Iic τ) = 1 :=
    (prob_compl_eq_zero_iff (s := Set.Iic τ) measurableSet_Iic).mp hc
  simp [Measure.real, huniv]

/-- For an atomless probability measure supported on $[0, 1]$, $\rho$-Lipschitzness implies
$1 \le \rho$. -/
theorem one_le_of_isLipschitzCondScore {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {ρ : ℝ} (hL : IsLipschitzCondScore ν ρ) :
    1 ≤ ρ := by
  have h01 := hL le_rfl zero_le_one le_rfl
  rw [unit_score_Iic_of_le_zero hsupp le_rfl, unit_score_Iic_of_one_le hsupp le_rfl] at h01
  linarith

/-- Extending $\rho$-Lipschitzness of an atomless $[0, 1]$-supported CDF from $[0, 1]$ to all of
$\mathbb{R}$. -/
theorem isLipschitzCondScore_all_real {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {ρ : ℝ} (hL : IsLipschitzCondScore ν ρ) {a b : ℝ} (hab : a ≤ b) :
    ν.real (Set.Iic b) - ν.real (Set.Iic a) ≤ ρ * (b - a) := by
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one (one_le_of_isLipschitzCondScore hsupp hL)
  let a' : ℝ := max 0 (min 1 a)
  let b' : ℝ := max 0 (min 1 b)
  have ha'0 : 0 ≤ a' := le_max_left _ _
  have hb'1 : b' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab)
  have hdiff : b' - a' ≤ b - a := by
    by_cases hb0 : min 1 b ≤ 0
    · have hb'0 : b' = 0 := max_eq_left hb0
      linarith
    · push Not at hb0
      have hb'_eq : b' = min 1 b := max_eq_right hb0.le
      have hb'_le : b' ≤ b := hb'_eq ▸ min_le_right 1 b
      by_cases ha1 : 1 ≤ a
      · have ha'_eq : a' = 1 := by
          dsimp [a']; rw [min_eq_left ha1, max_eq_right zero_le_one]
        linarith
      · push Not at ha1
        have ha'_ge : a ≤ a' := by
          dsimp [a']; rw [min_eq_right ha1.le]; exact le_max_right 0 a
        linarith
  have hval : ∀ t : ℝ, ν.real (Set.Iic t) = ν.real (Set.Iic (max 0 (min 1 t))) := by
    intro t
    rcases le_total t 0 with ht0 | ht0
    · have : max 0 (min 1 t) = 0 := by
        rw [min_eq_right (le_trans ht0 zero_le_one), max_eq_left ht0]
      rw [this, unit_score_Iic_of_le_zero hsupp ht0, unit_score_Iic_of_le_zero hsupp le_rfl]
    · rcases le_total t 1 with ht1 | ht1
      · rw [min_eq_right ht1, max_eq_right ht0]
      · have : max 0 (min 1 t) = 1 := by
          rw [min_eq_left ht1, max_eq_right zero_le_one]
        rw [this, unit_score_Iic_of_one_le hsupp ht1, unit_score_Iic_of_one_le hsupp le_rfl]
  rw [hval b, hval a]
  exact (hL ha'0 hab' hb'1).trans (mul_le_mul_of_nonneg_left hdiff hρ0)

end QuantilesAndLipschitz

/-! ### Pinball loss, marginal quantile consistency, and the patch operation -/

section PinballScalar

theorem pinballLoss_le_one {q τ s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ProbabilityTheory.pinballLoss q s τ ≤ 1 := by
  rw [ProbabilityTheory.pinballLoss_eq_ite]
  split_ifs <;> nlinarith

theorem continuous_pinballLoss_pair (q : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 p.1) := by
  simp_rw [ProbabilityTheory.pinballLoss_apply]
  fun_prop

theorem measurable_pinballLoss_pair (q : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 p.1) :=
  (continuous_pinballLoss_pair q).measurable

end PinballScalar

section PatchPure

variable {𝒳 : Type*}

/-- The patch operation $\mathrm{Patch}(f, B, \Delta)(x) = f(x) + \Delta \mathbf{1}_{x \in B}$. -/
noncomputable def patchModel (f : 𝒳 → ℝ) (B : Set 𝒳) (Δ : ℝ) (x : 𝒳) : ℝ :=
  f x + B.indicator (fun _ ↦ Δ) x

theorem patchModel_def (f : 𝒳 → ℝ) (B : Set 𝒳) (Δ : ℝ) :
    patchModel f B Δ = fun x ↦ f x + B.indicator (fun _ ↦ Δ) x := by
  rfl

theorem patchModel_apply (f : 𝒳 → ℝ) (B : Set 𝒳) (Δ : ℝ) (x : 𝒳) :
    patchModel f B Δ x = f x + B.indicator (fun _ ↦ Δ) x := by
  rfl

@[simp]
theorem patchModel_of_mem {f : 𝒳 → ℝ} {B : Set 𝒳} {Δ : ℝ} {x : 𝒳} (hx : x ∈ B) :
    patchModel f B Δ x = f x + Δ := by
  simp [patchModel_apply, hx]

@[simp]
theorem patchModel_of_not_mem {f : 𝒳 → ℝ} {B : Set 𝒳} {Δ : ℝ} {x : 𝒳} (hx : x ∉ B) :
    patchModel f B Δ x = f x := by
  simp [patchModel_apply, hx]

@[simp]
theorem patchModel_zero (f : 𝒳 → ℝ) (B : Set 𝒳) :
    patchModel f B 0 = f := by
  ext x; simp [patchModel_apply]

@[simp]
theorem patchModel_patchModel_same (f : 𝒳 → ℝ) (B : Set 𝒳) (Δ₁ Δ₂ : ℝ) :
    patchModel (patchModel f B Δ₁) B Δ₂ = patchModel f B (Δ₁ + Δ₂) := by
  ext x; by_cases hx : x ∈ B <;> simp [hx, add_assoc]

/-- Group-threshold bucket $B(f, v, G) = \{x \in \mathcal{X} \mid f(x) = v \land x \in G\}$. -/
def levelGroupSet (f : 𝒳 → ℝ) (v : ℝ) (G : Set 𝒳) : Set 𝒳 :=
  {x : 𝒳 | f x = v ∧ x ∈ G}

theorem levelGroupSet_def (f : 𝒳 → ℝ) (v : ℝ) (G : Set 𝒳) :
    levelGroupSet f v G = {x : 𝒳 | f x = v ∧ x ∈ G} := by
  rfl

@[simp]
theorem mem_levelGroupSet_iff {f : 𝒳 → ℝ} {v : ℝ} {G : Set 𝒳} {x : 𝒳} :
    x ∈ levelGroupSet f v G ↔ f x = v ∧ x ∈ G := by
  rfl

end PatchPure

section PinballRiskAndConsistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Expected pinball loss
$PB^{\mathcal{S}}_q(f) = \mathbb{E}_{(x, s) \sim \mathcal{S}}[L_q(f(x), s)]$
of predictor $f : \mathcal{X} \to \mathbb{R}$ under joint feature-score distribution
$\mathcal{S}$. -/
noncomputable def pinballRisk (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) : ℝ :=
  ∫ p, ProbabilityTheory.pinballLoss q p.2 (f p.1) ∂𝒮

theorem pinballRisk_def (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) :
    pinballRisk 𝒮 q f = ∫ p, ProbabilityTheory.pinballLoss q p.2 (f p.1) ∂𝒮 := by
  rfl

/-- Marginal $q$-quantile consistency error $|\mathcal{S}(s \le f(x)) - q|$ of a predictor
$f : \mathcal{X} \to \mathbb{R}$. -/
noncomputable def marginalQuantileError (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) : ℝ :=
  |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q|

theorem marginalQuantileError_def (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) :
    marginalQuantileError 𝒮 q f = |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q| := by
  rfl

/-- Predicate stating that $f$ has marginal $q$-quantile consistency error $\alpha$. -/
def HasMarginalQuantileError (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) (α : ℝ) : Prop :=
  marginalQuantileError 𝒮 q f = α

@[simp]
theorem hasMarginalQuantileError_iff {𝒮 : Measure (𝒳 × ℝ)} {q : ℝ} {f : 𝒳 → ℝ} {α : ℝ} :
    HasMarginalQuantileError 𝒮 q f α ↔ |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q| = α := by
  rfl

/-- Predicate stating that $f$ satisfies marginal $q$-quantile consistency
($\mathcal{S}(s \le f(x)) = q$). -/
def IsMarginalQuantileConsistent (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ) (f : 𝒳 → ℝ) : Prop :=
  𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} = q

@[simp]
theorem isMarginalQuantileConsistent_iff {𝒮 : Measure (𝒳 × ℝ)} {q : ℝ} {f : 𝒳 → ℝ} :
    IsMarginalQuantileConsistent 𝒮 q f ↔ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} = q := by
  rfl

theorem isMarginalQuantileConsistent_iff_error_zero
    {𝒮 : Measure (𝒳 × ℝ)} {q : ℝ} {f : 𝒳 → ℝ} :
    IsMarginalQuantileConsistent 𝒮 q f ↔ marginalQuantileError 𝒮 q f = 0 := by
  rw [isMarginalQuantileConsistent_iff, marginalQuantileError_def, abs_eq_zero, sub_eq_zero]

theorem measurable_patchModel {f : 𝒳 → ℝ} (hf : Measurable f) {B : Set 𝒳} (hB : MeasurableSet B)
    (Δ : ℝ) : Measurable (patchModel f B Δ) := by
  rw [patchModel_def]
  exact hf.add (measurable_const.indicator hB)

theorem measurableSet_levelGroupSet {f : 𝒳 → ℝ} (hf : Measurable f) (v : ℝ)
    {G : Set 𝒳} (hG : MeasurableSet G) : MeasurableSet (levelGroupSet f v G) :=
  (hf (measurableSet_singleton v)).inter hG

end PinballRiskAndConsistency

/-! ### `BatchGCP`: Linear group-offset models and convex pinball minimization -/

section BatchGCPModel

variable {𝒳 : Type*}

/-- The linear group-offset predictor
$\hat{f}(x; \lambda) = f(x) + \sum_{i} \lambda_i \mathbf{1}_{x \in g_i}$
used by `BatchGCP` over an indexed finite collection of groups
$g : \iota \to \mathrm{Set}\,\mathcal{X}$. -/
noncomputable def gcpModel {ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳)
    (lam : EuclideanSpace ℝ ι) (x : 𝒳) : ℝ :=
  f x + ∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) x

theorem gcpModel_def {ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳)
    (lam : EuclideanSpace ℝ ι) :
    gcpModel f g lam = fun x ↦ f x + ∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) x := by
  rfl

@[simp]
theorem gcpModel_apply {ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳)
    (lam : EuclideanSpace ℝ ι) (x : 𝒳) :
    gcpModel f g lam x = f x + ∑ i : ι, lam i * (g i).indicator (1 : 𝒳 → ℝ) x := by
  rfl

@[simp]
theorem gcpModel_zero {ι : Type*} [Fintype ι] (f : 𝒳 → ℝ) (g : ι → Set 𝒳) :
    gcpModel f g 0 = f := by
  ext x; simp [gcpModel_apply]

end BatchGCPModel

section BatchGCPSolution

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

theorem measurable_gcpModel {ι : Type*} [Fintype ι] {f : 𝒳 → ℝ} (hf : Measurable f)
    {g : ι → Set 𝒳} (hg : ∀ i, MeasurableSet (g i)) (lam : EuclideanSpace ℝ ι) :
    Measurable (gcpModel f g lam) := by
  rw [gcpModel_def]
  exact hf.add (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_const.indicator (hg i)))

/-- Predicate stating that $\lambda^* \in \mathbb{R}^\iota$ is an optimal `BatchGCP` parameter
vector minimizing expected pinball loss $PB^{\mathcal{S}}_q(\hat{f}(\cdot; \lambda))$ over all
$\lambda \in \mathbb{R}^\iota$. -/
def IsBatchGCPSolution {ι : Type*} [Fintype ι] (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ)
    (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (lamStar : EuclideanSpace ℝ ι) : Prop :=
  IsMinOn (fun lam : EuclideanSpace ℝ ι ↦ pinballRisk 𝒮 q (gcpModel f g lam)) Set.univ lamStar

theorem isBatchGCPSolution_def {ι : Type*} [Fintype ι] (𝒮 : Measure (𝒳 × ℝ)) (q : ℝ)
    (f : 𝒳 → ℝ) (g : ι → Set 𝒳) (lamStar : EuclideanSpace ℝ ι) :
    IsBatchGCPSolution 𝒮 q f g lamStar =
      IsMinOn (fun lam : EuclideanSpace ℝ ι ↦ pinballRisk 𝒮 q (gcpModel f g lam))
        Set.univ lamStar := by
  rfl

@[simp]
theorem isBatchGCPSolution_iff {ι : Type*} [Fintype ι] {𝒮 : Measure (𝒳 × ℝ)} {q : ℝ}
    {f : 𝒳 → ℝ} {g : ι → Set 𝒳} {lamStar : EuclideanSpace ℝ ι} :
    IsBatchGCPSolution 𝒮 q f g lamStar ↔
      ∀ lam : EuclideanSpace ℝ ι,
        pinballRisk 𝒮 q (gcpModel f g lamStar) ≤ pinballRisk 𝒮 q (gcpModel f g lam) := by
  simp [isBatchGCPSolution_def, IsMinOn, IsMinFilter]

end BatchGCPSolution

end Papers.arxiv_2209_15145
