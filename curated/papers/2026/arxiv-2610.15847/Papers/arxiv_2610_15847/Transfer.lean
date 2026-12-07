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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Risk Model, Residual-Information Certificate, and Chain-Rule Transfer

This module formalizes the learning risk model, sub-Gaussian loss assumption, residual-information
certificate $\mathsf{h}_\epsilon(P_{XY}) = \min\{H(Y), H(Y \mid X) + \epsilon\}$, and chain-rule
information-transfer inequality for general standard Borel random variables from Sections I–II and
Appendices B and O of Amirreza Zamani, Parastoo Sadeghi, and Mikael Skoglund, *"Residual-Information
Generalization Bounds Under Selective Privacy: Extended Version"* (`arXiv:2610.15847v1`), under
standard Lean axioms.

## Main declarations

- `populationRisk`, `empiricalRisk`, `genError`, `centeredEmpiricalAvg`, `IsSubgaussianLoss`,
  `isSubgaussianLoss_of_mem_Icc`, `coe_subgaussianParam_Icc`: population and empirical risk,
  generalization error, centered empirical average, and $\sigma^2$-sub-Gaussian loss model.
- `residualInfoCert`, `residualInfoCertRV`, `residualInfoCertRV_eq`, `residualInfoCert_eq_add_min`,
  `residualInfoCertRV_eq_add_min`, `continuous_residualInfoCert`, `monotone_residualInfoCert`,
  `concaveOn_residualInfoCert`, `lipschitzWith_residualInfoCert`, `residualInfoCert_zero`,
  `residualInfoCert_of_mutualInfo_le`, `residualInfoCert_nonneg` (and `RV` counterparts):
  residual-information certificate and its structural properties (Proposition 1).
- `mutualInfoRV_le_ofReal_shannonEntropyRVReal_right`,
  `condMutualInfoRV_le_ofReal_condEntropyRVReal_right`,
  `toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV`,
  `toReal_mutualInfoRV_prod_right_eq_snd_add_condMutualInfoRV`,
  `toReal_mutualInfoRV_le_prod_right_fst`, `toReal_mutualInfoRV_le_prod_right_snd`,
  `toReal_mutualInfoRV_le_add_condEntropyRVReal`, `toReal_mutualInfoRV_le_residualInfoCertRV`,
  `toReal_mutualInfoRV_block_le_residualInfoCertRV`,
  `toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero`,
  `toReal_mutualInfoRV_postprocess_le_residualInfoCertRV`: general standard-Borel chain-rule
  transfer (Lemma 2), full-sample data-processing projections, and Markov post-processing stability.

## Source correspondence

- `\label{eq:risk}`, `\label{eq:centered-average}`: `populationRisk`, `empiricalRisk`, `genError`,
  `centeredEmpiricalAvg`, `IsSubgaussianLoss`, `isSubgaussianLoss_of_mem_Icc`,
  `coe_subgaussianParam_Icc`.
- `\label{eq:h-def}`,
  `\label{eq:app-h-piecewise}`: `residualInfoCert`, `residualInfoCertRV`,
  `residualInfoCert_eq_add_min`, `continuous_residualInfoCert`, `monotone_residualInfoCert`,
  `concaveOn_residualInfoCert`, `lipschitzWith_residualInfoCert`, `residualInfoCert_zero`,
  `residualInfoCert_of_mutualInfo_le`.
- `\label{eq:intro-chain}`, `\label{eq:app-full-identity}`:
  `toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV`,
  `toReal_mutualInfoRV_prod_right_eq_snd_add_condMutualInfoRV`,
  `toReal_mutualInfoRV_le_prod_right_fst`, `toReal_mutualInfoRV_le_prod_right_snd`,
  `toReal_mutualInfoRV_le_add_condEntropyRVReal`, `toReal_mutualInfoRV_le_residualInfoCertRV`,
  `toReal_mutualInfoRV_block_le_residualInfoCertRV`,
  `toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero`,
  `toReal_mutualInfoRV_postprocess_le_residualInfoCertRV`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

section RiskModel
variable {W Y : Type*}

/-- Population risk $L_P(w) = \mathbb{E}_{Y \sim P_Y}[\ell(w, Y)]$ of hypothesis $w$ under task
marginal $P_Y$ and loss function $\ell : W \to Y \to \mathbb{R}$. -/
def populationRisk [MeasurableSpace Y] (P_Y : Measure Y) (ℓ : W → Y → ℝ) (w : W) : ℝ :=
  ∫ y, ℓ w y ∂P_Y

/-- Definitional unfolding of `populationRisk`. -/
theorem populationRisk_def [MeasurableSpace Y] (P_Y : Measure Y) (ℓ : W → Y → ℝ) (w : W) :
    populationRisk P_Y ℓ w = ∫ y, ℓ w y ∂P_Y := by
  unfold populationRisk; rfl

/-- Empirical risk $L_n(w) = \frac{1}{n} \sum_{i=1}^n \ell(w, y_i)$ of hypothesis $w$ on a task
sample $y : \mathrm{Fin}\; n \to Y$. -/
def empiricalRisk {n : ℕ} (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (y i)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) :
    empiricalRisk ℓ w y = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ w (y i) := by
  unfold empiricalRisk; rfl

/-- Generalization error $\mathrm{gen}(w, y^n) = L_P(w) - L_n(w)$ of hypothesis $w$ on task sample
$y : \mathrm{Fin}\; n \to Y$. -/
def genError [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y) (ℓ : W → Y → ℝ) (w : W)
    (y : Fin n → Y) : ℝ :=
  populationRisk P_Y ℓ w - empiricalRisk ℓ w y

/-- Definitional unfolding of `genError`. -/
theorem genError_def [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y) (ℓ : W → Y → ℝ) (w : W)
    (y : Fin n → Y) :
    genError P_Y ℓ w y = populationRisk P_Y ℓ w - empiricalRisk ℓ w y := by
  unfold genError; rfl

/-- Centered empirical average $F(w, y^n) = L_n(w) - L_P(w) = -\mathrm{gen}(w, y^n)$. -/
def centeredEmpiricalAvg [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y) (ℓ : W → Y → ℝ) (w : W)
    (y : Fin n → Y) : ℝ :=
  empiricalRisk ℓ w y - populationRisk P_Y ℓ w

/-- Definitional unfolding of `centeredEmpiricalAvg`. -/
theorem centeredEmpiricalAvg_def [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y) (ℓ : W → Y → ℝ)
    (w : W) (y : Fin n → Y) :
    centeredEmpiricalAvg P_Y ℓ w y = empiricalRisk ℓ w y - populationRisk P_Y ℓ w := by
  unfold centeredEmpiricalAvg; rfl

/-- The centered empirical average is the negation of the generalization error. -/
@[simp, grind =]
theorem centeredEmpiricalAvg_eq_neg_genError [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y)
    (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) :
    centeredEmpiricalAvg P_Y ℓ w y = -genError P_Y ℓ w y := by
  rw [centeredEmpiricalAvg_def, genError_def, neg_sub]

/-- The negation of the centered empirical average equals the generalization error. -/
@[grind =]
theorem neg_centeredEmpiricalAvg_eq_genError [MeasurableSpace Y] {n : ℕ} (P_Y : Measure Y)
    (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) :
    -centeredEmpiricalAvg P_Y ℓ w y = genError P_Y ℓ w y := by
  rw [centeredEmpiricalAvg_eq_neg_genError, neg_neg]

/-- For $n > 0$, the generalization error equals the sample average of the pointwise centered
deviations $L_P(w) - \ell(w, y_i)$. -/
theorem genError_eq_sum [MeasurableSpace Y] {n : ℕ} (hn : 0 < n) (P_Y : Measure Y)
    (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) :
    genError P_Y ℓ w y = (n : ℝ)⁻¹ * ∑ i : Fin n, (populationRisk P_Y ℓ w - ℓ w (y i)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [genError_def, empiricalRisk_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn']

/-- For $n > 0$, the centered empirical average equals the sample average of the pointwise centered
losses $\ell(w, y_i) - L_P(w)$. -/
theorem centeredEmpiricalAvg_eq_sum [MeasurableSpace Y] {n : ℕ} (hn : 0 < n) (P_Y : Measure Y)
    (ℓ : W → Y → ℝ) (w : W) (y : Fin n → Y) :
    centeredEmpiricalAvg P_Y ℓ w y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (ℓ w (y i) - populationRisk P_Y ℓ w) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [centeredEmpiricalAvg_def, empiricalRisk_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn']

/-- A loss function $\ell : W \to Y \to \mathbb{R}$ is $\sigma^2$-sub-Gaussian under $P_Y$ if for
every fixed $w \in W$, the centered loss $y \mapsto \ell(w, y) - L_P(w)$ has a sub-Gaussian moment
generating function with parameter $\sigma^2$ under $P_Y$. -/
def IsSubgaussianLoss [MeasurableSpace Y] (P_Y : Measure Y) (ℓ : W → Y → ℝ) (σSq : ℝ≥0) : Prop :=
  ∀ w : W, HasSubgaussianMGF (fun y ↦ ℓ w y - populationRisk P_Y ℓ w) σSq P_Y

/-- Definitional unfolding of `IsSubgaussianLoss`. -/
theorem isSubgaussianLoss_def [MeasurableSpace Y] (P_Y : Measure Y) (ℓ : W → Y → ℝ) (σSq : ℝ≥0) :
    IsSubgaussianLoss P_Y ℓ σSq =
      ∀ w : W, HasSubgaussianMGF (fun y ↦ ℓ w y - populationRisk P_Y ℓ w) σSq P_Y := by
  unfold IsSubgaussianLoss; rfl

/-- Characterization of `IsSubgaussianLoss`. -/
@[simp, grind =]
theorem isSubgaussianLoss_iff [MeasurableSpace Y] (P_Y : Measure Y) (ℓ : W → Y → ℝ) (σSq : ℝ≥0) :
    IsSubgaussianLoss P_Y ℓ σSq ↔
      ∀ w : W, HasSubgaussianMGF (fun y ↦ ℓ w y - populationRisk P_Y ℓ w) σSq P_Y := by
  unfold IsSubgaussianLoss; rfl

/-- Under `IsSubgaussianLoss P_Y ℓ σSq`, the negated centered loss $y \mapsto L_P(w) - \ell(w, y)$
also has a sub-Gaussian MGF with parameter $\sigma^2$ for every $w \in W$. -/
theorem IsSubgaussianLoss.hasSubgaussianMGF_sub_left [MeasurableSpace Y] {P_Y : Measure Y}
    {ℓ : W → Y → ℝ} {σSq : ℝ≥0} (h : IsSubgaussianLoss P_Y ℓ σSq) (w : W) :
    HasSubgaussianMGF (fun y ↦ populationRisk P_Y ℓ w - ℓ w y) σSq P_Y :=
  ((h w).neg).congr (ae_of_all _ fun _ ↦ by simp)

/-- By Hoeffding's lemma, any loss $\ell(w, Y)$ taking values almost surely in $[a, b]$ under a
probability measure $P_Y$ is sub-Gaussian with parameter $(\|b - a\|_+ / 2)^2$. -/
theorem isSubgaussianLoss_of_mem_Icc [MeasurableSpace Y] (P_Y : Measure Y)
    [IsProbabilityMeasure P_Y] {ℓ : W → Y → ℝ} {a b : ℝ}
    (hmeas : ∀ w : W, AEMeasurable (ℓ w) P_Y)
    (hbnd : ∀ w : W, ∀ᵐ y ∂P_Y, ℓ w y ∈ Set.Icc a b) :
    IsSubgaussianLoss P_Y ℓ ((‖b - a‖₊ / 2) ^ 2) := fun w ↦
  hasSubgaussianMGF_of_mem_Icc (hmeas w) (hbnd w)

/-- The real cast of Hoeffding's bounded-loss sub-Gaussian parameter $(\|b - a\|_+ / 2)^2$ equals
$(b - a)^2 / 4$. -/
theorem coe_subgaussianParam_Icc (a b : ℝ) :
    (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
  push_cast; rw [Real.norm_eq_abs, div_pow, sq_abs]; norm_num

end RiskModel

section ResidualInfoCert
variable {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Residual-information certificate
$\mathsf{h}_\epsilon(P_{XY}) = \min\{H(Y), H(Y \mid X) + \epsilon\}$ of a joint law $P_{XY}$ on
$X \times Y$ at privacy budget $\epsilon \in \mathbb{R}$. -/
def residualInfoCert (P_XY : Measure (X × Y)) (ε : ℝ) : ℝ :=
  min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + ε)

/-- Definitional unfolding of `residualInfoCert`. -/
theorem residualInfoCert_def (P_XY : Measure (X × Y)) (ε : ℝ) :
    residualInfoCert P_XY ε =
      min (shannonEntropyReal P_XY.snd) (condEntropyReal (P_XY.map Prod.swap) + ε) := by
  unfold residualInfoCert; rfl

/-- Residual-information certificate
$\mathsf{h}_\epsilon(X, Y) = \min\{H(Y), H(Y \mid X) + \epsilon\}$ for random variables
$X : \Omega \to \mathcal{X}$ and $Y : \Omega \to \mathcal{Y}$ under $P$. -/
def residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) (ε : ℝ) : ℝ :=
  min (shannonEntropyRVReal Y_rv P) (condEntropyRVReal Y_rv X_rv P + ε)

/-- Definitional unfolding of `residualInfoCertRV`. -/
theorem residualInfoCertRV_def (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) (ε : ℝ) :
    residualInfoCertRV X_rv Y_rv P ε =
      min (shannonEntropyRVReal Y_rv P) (condEntropyRVReal Y_rv X_rv P + ε) := by
  unfold residualInfoCertRV; rfl

/-- For almost-everywhere measurable random variables $X$ and $Y$, `residualInfoCertRV` coincides
with `residualInfoCert` of their joint pushforward law. -/
theorem residualInfoCertRV_eq {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω}
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) (ε : ℝ) :
    residualInfoCertRV X_rv Y_rv P ε =
      residualInfoCert (P.map fun ω ↦ (X_rv ω, Y_rv ω)) ε := by
  have hswap : (P.map fun ω ↦ (X_rv ω, Y_rv ω)).map Prod.swap =
      P.map fun ω ↦ (Y_rv ω, X_rv ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]; rfl
  rw [residualInfoCertRV_def, residualInfoCert_def, Measure.snd_map_prodMk₀ hX hY, hswap,
    shannonEntropyRVReal_def, condEntropyRVReal_def]

/-- For a joint probability measure $P_{XY}$ on $X \times Y$, the mutual information satisfies
$I(X; Y) = H(Y) - H(Y \mid X)$. -/
theorem toReal_mutualInfo_eq_snd_sub_condEntropyReal_swap [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] :
    (mutualInfo P_XY).toReal =
      shannonEntropyReal P_XY.snd - condEntropyReal (P_XY.map Prod.swap) := by
  linarith [toReal_mutualInfo_eq P_XY, shannonEntropyReal_eq_fst_add_condEntropyReal_swap P_XY]

/-- Piecewise affine saturation representation of the residual-information certificate:
$\mathsf{h}_\epsilon(P_{XY}) = H(Y \mid X) + \min\{\epsilon, I(X; Y)\}$. -/
theorem residualInfoCert_eq_add_min [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] (ε : ℝ) :
    residualInfoCert P_XY ε =
      condEntropyReal (P_XY.map Prod.swap) + min ε (mutualInfo P_XY).toReal := by
  have hY : shannonEntropyReal P_XY.snd =
      condEntropyReal (P_XY.map Prod.swap) + (mutualInfo P_XY).toReal := by
    linarith [toReal_mutualInfo_eq_snd_sub_condEntropyReal_swap P_XY]
  rw [residualInfoCert_def, hY, ← min_add_add_left, min_comm]

/-- Piecewise affine saturation representation of the random-variable residual-information
certificate: $\mathsf{h}_\epsilon(X, Y) = H(Y \mid X) + \min\{\epsilon, I(X; Y)\}$. -/
theorem residualInfoCertRV_eq_add_min [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) (ε : ℝ) :
    residualInfoCertRV X_rv Y_rv P ε =
      condEntropyRVReal Y_rv X_rv P + min ε (mutualInfoRV X_rv Y_rv P).toReal := by
  rw [residualInfoCertRV_eq hX hY, residualInfoCert_eq_add_min, ← mutualInfoRV_def,
    condEntropyRVReal_def,
    AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hY)]
  rfl

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(P_{XY})$ is continuous. -/
theorem continuous_residualInfoCert (P_XY : Measure (X × Y)) :
    Continuous (residualInfoCert P_XY) := by unfold residualInfoCert; fun_prop

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(X, Y)$ is continuous. -/
theorem continuous_residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) :
    Continuous (residualInfoCertRV X_rv Y_rv P) := by unfold residualInfoCertRV; fun_prop

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(P_{XY})$ is nondecreasing. -/
theorem monotone_residualInfoCert (P_XY : Measure (X × Y)) :
    Monotone (residualInfoCert P_XY) :=
  fun _ _ hxy ↦ min_le_min_left _ (add_le_add_right hxy _)

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(X, Y)$ is nondecreasing. -/
theorem monotone_residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) :
    Monotone (residualInfoCertRV X_rv Y_rv P) :=
  fun _ _ hxy ↦ min_le_min_left _ (add_le_add_right hxy _)

private lemma concaveOn_min_const_add (c d : ℝ) :
    ConcaveOn ℝ Set.univ (fun ε : ℝ ↦ min c (d + ε)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · calc a * min c (d + x) + b * min c (d + y)
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = c := by linear_combination c * hab
  · calc a * min c (d + x) + b * min c (d + y)
        ≤ a * (d + x) + b * (d + y) := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = d + (a * x + b * y) := by linear_combination d * hab

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(P_{XY})$ is concave on $\mathbb{R}$. -/
theorem concaveOn_residualInfoCert (P_XY : Measure (X × Y)) :
    ConcaveOn ℝ Set.univ (residualInfoCert P_XY) := concaveOn_min_const_add _ _

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(X, Y)$ is concave on $\mathbb{R}$. -/
theorem concaveOn_residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) :
    ConcaveOn ℝ Set.univ (residualInfoCertRV X_rv Y_rv P) := concaveOn_min_const_add _ _

private lemma abs_min_const_add_sub_le (a b x y : ℝ) :
    |min a (b + x) - min a (b + y)| ≤ |x - y| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [le_min ((sub_le_self _ (abs_nonneg (x - y))).trans (min_le_left a (b + y)))
      (by linarith [min_le_right a (b + y), neg_abs_le (x - y)] :
        min a (b + y) - |x - y| ≤ b + x)]
  · linarith [le_min ((sub_le_self _ (abs_nonneg (x - y))).trans (min_le_left a (b + x)))
      (by linarith [min_le_right a (b + x), le_abs_self (x - y)] :
        min a (b + x) - |x - y| ≤ b + y)]

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(P_{XY})$ is $1$-Lipschitz. -/
theorem lipschitzWith_residualInfoCert (P_XY : Measure (X × Y)) :
    LipschitzWith 1 (residualInfoCert P_XY) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, residualInfoCert_def] using
      abs_min_const_add_sub_le _ _ x y

/-- The map $\epsilon \mapsto \mathsf{h}_\epsilon(X, Y)$ is $1$-Lipschitz. -/
theorem lipschitzWith_residualInfoCertRV (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) :
    LipschitzWith 1 (residualInfoCertRV X_rv Y_rv P) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, residualInfoCertRV_def] using
      abs_min_const_add_sub_le _ _ x y

/-- At zero privacy budget, $\mathsf{h}_0(P_{XY}) = H(Y \mid X)$. -/
@[simp, grind =]
theorem residualInfoCert_zero [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] :
    residualInfoCert P_XY 0 = condEntropyReal (P_XY.map Prod.swap) := by
  rw [residualInfoCert_eq_add_min, min_eq_left ENNReal.toReal_nonneg, add_zero]

/-- At zero privacy budget, $\mathsf{h}_0(X, Y) = H(Y \mid X)$. -/
@[simp, grind =]
theorem residualInfoCertRV_zero [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    residualInfoCertRV X_rv Y_rv P 0 = condEntropyRVReal Y_rv X_rv P := by
  rw [residualInfoCertRV_eq_add_min hX hY, min_eq_left ENNReal.toReal_nonneg, add_zero]

/-- When $\epsilon \ge I(X; Y)$, the residual-information certificate saturates at
$\mathsf{h}_\epsilon(P_{XY}) = H(Y)$. -/
theorem residualInfoCert_of_mutualInfo_le [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY]
    {ε : ℝ} (hε : (mutualInfo P_XY).toReal ≤ ε) :
    residualInfoCert P_XY ε = shannonEntropyReal P_XY.snd := by
  rw [residualInfoCert_eq_add_min, min_eq_right hε]
  linarith [toReal_mutualInfo_eq_snd_sub_condEntropyReal_swap P_XY]

/-- When $\epsilon \ge I(X; Y)$, the random-variable residual-information certificate saturates at
$\mathsf{h}_\epsilon(X, Y) = H(Y)$. -/
theorem residualInfoCertRV_of_mutualInfoRV_le [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P)
    {ε : ℝ} (hε : (mutualInfoRV X_rv Y_rv P).toReal ≤ ε) :
    residualInfoCertRV X_rv Y_rv P ε = shannonEntropyRVReal Y_rv P := by
  rw [mutualInfoRV_def] at hε
  rw [residualInfoCertRV_eq hX hY, residualInfoCert_of_mutualInfo_le _ hε,
    Measure.snd_map_prodMk₀ hX hY, shannonEntropyRVReal_def]

/-- For $\epsilon \ge 0$, the residual-information certificate $\mathsf{h}_\epsilon(P_{XY})$ is
nonnegative. -/
theorem residualInfoCert_nonneg [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P_XY : Measure (X × Y)) [IsProbabilityMeasure P_XY] {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ residualInfoCert P_XY ε :=
  le_min (shannonEntropyReal_nonneg P_XY.snd)
    (add_nonneg (condEntropyReal_nonneg (P_XY.map Prod.swap)) hε)

/-- For $\epsilon \ge 0$, the random-variable residual-information certificate
$\mathsf{h}_\epsilon(X, Y)$ is nonnegative. -/
theorem residualInfoCertRV_nonneg [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ residualInfoCertRV X_rv Y_rv P ε :=
  le_min (shannonEntropyReal_nonneg (P.map Y_rv))
    (add_nonneg (condEntropyRVReal_nonneg Y_rv X_rv P) hε)

end ResidualInfoCert

section ChainRuleTransfer
variable {Ω U U' X Y : Type*} [MeasurableSpace Ω]

private lemma nonempty_of_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma discreteMeasurableSpace_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s ↦ (Set.toFinite s).measurableSet⟩

/-- For any standard Borel random variable $U$ and any finite-alphabet random variable $Y$,
$I(U; Y) \le H(Y)$ in `ℝ≥0∞`. -/
theorem mutualInfoRV_le_ofReal_shannonEntropyRVReal_right
    [MeasurableSpace U] [StandardBorelSpace U]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hY : AEMeasurable Y_rv P) :
    mutualInfoRV U_rv Y_rv P ≤ ENNReal.ofReal (shannonEntropyRVReal Y_rv P) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty U := ⟨U_rv (Classical.arbitrary Ω)⟩
  have : Nonempty Y := ⟨Y_rv (Classical.arbitrary Ω)⟩
  have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_of_finite
  have hcomm : mutualInfoRV U_rv Y_rv P = mutualInfoRV Y_rv U_rv P := mutualInfoRV_comm hU hY
  have heq_unit : mutualInfoRV Y_rv U_rv P =
      mutualInfoRV Y_rv (fun ω ↦ (U_rv ω, ())) P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le hY (hU.prodMk measurable_const.aemeasurable)
        measurable_id measurable_fst
    · exact mutualInfoRV_comp_le hY hU measurable_id (measurable_id.prodMk measurable_const)
  have hchain := mutualInfoRV_prod_right_eq_add hY hU (measurable_const (a := ())).aemeasurable
  have hind : Y_rv ⟂ᵢ[P] (fun _ : Ω ↦ ()) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rcases Set.eq_empty_or_nonempty t with rfl | ⟨⟨⟩, ht⟩
    · simp
    · have ht_univ : t = Set.univ := Set.eq_univ_of_forall fun u ↦ by cases u; exact ht
      simp [ht_univ]
  have hzero : mutualInfoRV Y_rv (fun _ : Ω ↦ ()) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hY measurable_const.aemeasurable).2 hind
  rw [hcomm, heq_unit, hchain, hzero, zero_add]
  exact condMutualInfoRV_le_ofReal_shannonEntropyRVReal hY hU measurable_const.aemeasurable

/-- Real-valued entropy cap for general standard Borel $U$ and finite-alphabet $Y$:
$(I(U; Y))_{\mathbb{R}} \le H(Y)$. -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal_right
    [MeasurableSpace U] [StandardBorelSpace U]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv Y_rv P).toReal ≤ shannonEntropyRVReal Y_rv P :=
  ENNReal.toReal_le_of_le_ofReal (shannonEntropyReal_nonneg (P.map Y_rv))
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal_right hU hY)

/-- Finiteness of mutual information between any standard Borel random variable $U$ and any
finite-alphabet random variable $Y$. -/
theorem mutualInfoRV_ne_top_of_finite_right
    [MeasurableSpace U] [StandardBorelSpace U]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hY : AEMeasurable Y_rv P) :
    mutualInfoRV U_rv Y_rv P ≠ ∞ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal_right hU hY)

/-- Conditional mutual information $I(U; Y \mid X)$ never exceeds the conditional entropy
$H(Y \mid X)$ for any standard Borel $U$ and finite-alphabet $(X, Y)$. -/
theorem condMutualInfoRV_le_ofReal_condEntropyRVReal_right
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Nonempty Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    condMutualInfoRV U_rv Y_rv X_rv P ≤ ENNReal.ofReal (condEntropyRVReal Y_rv X_rv P) := by
  have : DiscreteMeasurableSpace X := discreteMeasurableSpace_of_finite
  have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_of_finite
  let ρ : Measure (X × (U × Y)) := P.map fun ω ↦ (X_rv ω, (U_rv ω, Y_rv ω))
  let μ_YX : Measure (Y × X) := P.map fun ω ↦ (Y_rv ω, X_rv ω)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX.prodMk (hU.prodMk hY)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfst_eq : ρ.fst = μ_YX.snd := by
    rw [Measure.fst_map_prodMk₀ hX (hU.prodMk hY), Measure.snd_map_prodMk₀ hY hX]
  have hdisj : ρ = ρ.fst ⊗ₘ ρ.condKernel := (ρ.disintegrate ρ.condKernel).symm
  have hjoint_eq : ∀ (x : X) (y : Y),
      ρ.fst.real {x} * (ρ.condKernel x).snd.real {y} = μ_YX.real {(y, x)} := fun x y ↦ by
    have hset : MeasurableSet (({x} : Set X) ×ˢ ((Set.univ : Set U) ×ˢ ({y} : Set Y))) :=
      (measurableSet_singleton x).prod (MeasurableSet.univ.prod (measurableSet_singleton y))
    have hcomp := congrArg (fun m : Measure (X × (U × Y)) ↦
      m (({x} : Set X) ×ˢ ((Set.univ : Set U) ×ˢ ({y} : Set Y)))) hdisj
    rw [Measure.compProd_apply hset, lintegral_fintype] at hcomp
    have hsum : (∑ a : X, ρ.condKernel a (Prod.mk a ⁻¹' ({x} ×ˢ ((Set.univ : Set U) ×ˢ {y}))) *
        ρ.fst {a}) = (ρ.condKernel x).snd {y} * ρ.fst {x} := by
      rw [Finset.sum_eq_single x]
      · congr 1
        rw [Measure.snd_apply (measurableSet_singleton y)]
        congr 1; ext ⟨u, y'⟩; simp
      · intro a _ hax
        have hempty :
            Prod.mk a ⁻¹' (({x} : Set X) ×ˢ ((Set.univ : Set U) ×ˢ ({y} : Set Y))) = ∅ := by
          ext ⟨u, y'⟩; simp [hax]
        rw [hempty, measure_empty, zero_mul]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hlhs : ρ (({x} : Set X) ×ˢ ((Set.univ : Set U) ×ˢ ({y} : Set Y))) = μ_YX {(y, x)} := by
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk (hU.prodMk hY)) hset,
        Measure.map_apply_of_aemeasurable (hY.prodMk hX) (measurableSet_singleton (y, x))]
      congr 1; ext ω; simp [and_comm]
    rw [hlhs, hsum, mul_comm] at hcomp
    have hreal := congrArg ENNReal.toReal hcomp
    rw [ENNReal.toReal_mul] at hreal
    exact hreal.symm
  have hfiber_le : ∀ x : X,
      mutualInfo (ρ.condKernel x) * ρ.fst {x} ≤
        ENNReal.ofReal (∑ y : Y,
          μ_YX.real {(y, x)} * Real.log (μ_YX.snd.real {x} / μ_YX.real {(y, x)})) := fun x ↦ by
    by_cases hx : ρ.fst {x} = 0
    · have hx_real : ρ.fst.real {x} = 0 := by simp [Measure.real, hx]
      have hterm0 : ∀ y : Y, μ_YX.real {(y, x)} = 0 := fun y ↦ by
        rw [← hjoint_eq x y, hx_real, zero_mul]
      simp [hx, hterm0]
    · have hmi_le : mutualInfo (ρ.condKernel x) ≤
          ENNReal.ofReal (shannonEntropyReal (ρ.condKernel x).snd) := by
        have h := mutualInfoRV_le_ofReal_shannonEntropyRVReal_right
          (U_rv := Prod.fst) (Y_rv := Prod.snd) (P := ρ.condKernel x)
          measurable_fst.aemeasurable measurable_snd.aemeasurable
        simpa [mutualInfoRV_def, Measure.map_id, shannonEntropyRVReal_def, Measure.snd] using h
      have hx_pos : 0 < ρ.fst.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
      have hmul_le : mutualInfo (ρ.condKernel x) * ρ.fst {x} ≤
          ENNReal.ofReal (shannonEntropyReal (ρ.condKernel x).snd * ρ.fst.real {x}) := by
        calc mutualInfo (ρ.condKernel x) * ρ.fst {x}
            ≤ ENNReal.ofReal (shannonEntropyReal (ρ.condKernel x).snd) * ρ.fst {x} := by gcongr
          _ = ENNReal.ofReal (shannonEntropyReal (ρ.condKernel x).snd) *
                ENNReal.ofReal (ρ.fst.real {x}) := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          _ = ENNReal.ofReal (shannonEntropyReal (ρ.condKernel x).snd * ρ.fst.real {x}) :=
              (ENNReal.ofReal_mul (shannonEntropyReal_nonneg _)).symm
      refine hmul_le.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [shannonEntropyReal_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← hfst_eq, ← hjoint_eq x y, Real.negMulLog]
      by_cases hy : (ρ.condKernel x).snd.real {y} = 0
      · simp [hy]
      · have hdiv : ρ.fst.real {x} / (ρ.fst.real {x} * (ρ.condKernel x).snd.real {y}) =
            ((ρ.condKernel x).snd.real {y})⁻¹ := by
          have := hx_pos.ne'; field_simp
        rw [hdiv, Real.log_inv]; ring
  rw [condMutualInfoRV_def, lintegral_fintype]
  have hsum_le : (∑ x : X, mutualInfo (ρ.condKernel x) * ρ.fst {x}) ≤
      ∑ x : X, ENNReal.ofReal (∑ y : Y,
        μ_YX.real {(y, x)} * Real.log (μ_YX.snd.real {x} / μ_YX.real {(y, x)})) :=
    Finset.sum_le_sum fun x _ ↦ hfiber_le x
  refine hsum_le.trans_eq ?_
  have hinner_nn : ∀ x : X, 0 ≤ ∑ y : Y,
      μ_YX.real {(y, x)} * Real.log (μ_YX.snd.real {x} / μ_YX.real {(y, x)}) := fun x ↦ by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hxy : μ_YX.real {(y, x)} = 0
    · simp [hxy]
    · have hxy_pos : 0 < μ_YX.real {(y, x)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hxy)
      have hle : μ_YX.real {(y, x)} ≤ μ_YX.snd.real {x} := by
        rw [← hfst_eq, ← hjoint_eq x y]
        have h1 : (ρ.condKernel x).snd.real {y} ≤ 1 := by
          have hm := measureReal_mono (μ := (ρ.condKernel x).snd) (Set.subset_univ ({y} : Set Y))
          rwa [probReal_univ] at hm
        nlinarith [measureReal_nonneg (μ := ρ.fst) (s := {x})]
      exact mul_nonneg hxy_pos.le (Real.log_nonneg ((one_le_div hxy_pos).2 hle))
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hinner_nn x, condEntropyRVReal_def,
    condEntropyReal_def]

/-- Real-valued bound on conditional mutual information by conditional entropy for general standard
Borel $U$ and finite-alphabet $(X, Y)$: $(I(U; Y \mid X))_{\mathbb{R}} \le H(Y \mid X)$. -/
theorem toReal_condMutualInfoRV_le_condEntropyRVReal_right
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Nonempty Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (condMutualInfoRV U_rv Y_rv X_rv P).toReal ≤ condEntropyRVReal Y_rv X_rv P :=
  ENNReal.toReal_le_of_le_ofReal (condEntropyRVReal_nonneg Y_rv X_rv P)
    (condMutualInfoRV_le_ofReal_condEntropyRVReal_right hU hX hY)

/-- First-order mutual information chain rule for general standard Borel $U$ and finite-alphabet
$(X, Y)$: $I(U; X, Y) = I(U; X) + I(U; Y \mid X)$. -/
theorem toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P).toReal =
      (mutualInfoRV U_rv X_rv P).toReal + (condMutualInfoRV U_rv Y_rv X_rv P).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hswap : mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P =
      mutualInfoRV U_rv (fun ω ↦ (Y_rv ω, X_rv ω)) P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le hU (hY.prodMk hX) measurable_id measurable_swap
    · exact mutualInfoRV_comp_le hU (hX.prodMk hY) measurable_id measurable_swap
  rw [hswap, mutualInfoRV_prod_right_eq_add hU hY hX, ENNReal.toReal_add]
  · exact mutualInfoRV_ne_top_of_finite_right hU hX
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_condEntropyRVReal_right hU hX hY)

/-- Second-order mutual information chain rule for general standard Borel $U$ and finite-alphabet
$(X, Y)$: $I(U; X, Y) = I(U; Y) + I(U; X \mid Y)$. -/
theorem toReal_mutualInfoRV_prod_right_eq_snd_add_condMutualInfoRV
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P).toReal =
      (mutualInfoRV U_rv Y_rv P).toReal + (condMutualInfoRV U_rv X_rv Y_rv P).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [mutualInfoRV_prod_right_eq_add hU hX hY, ENNReal.toReal_add]
  · exact mutualInfoRV_ne_top_of_finite_right hU hY
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_condEntropyRVReal_right hU hY hX)

/-- Full-sample data-processing projection onto the first coordinate:
$I(U; X) \le I(U; X, Y)$ for general standard Borel $U$ and finite-alphabet $(X, Y)$. -/
theorem toReal_mutualInfoRV_le_prod_right_fst
    [MeasurableSpace U] [StandardBorelSpace U]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv X_rv P).toReal ≤
      (mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P).toReal := by
  have hle : mutualInfoRV U_rv X_rv P ≤ mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P :=
    mutualInfoRV_comp_le hU (hX.prodMk hY) measurable_id measurable_fst
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_finite_right hU (hX.prodMk hY)) hle

/-- Full-sample data-processing projection onto the second coordinate:
$I(U; Y) \le I(U; X, Y)$ for general standard Borel $U$ and finite-alphabet $(X, Y)$. -/
theorem toReal_mutualInfoRV_le_prod_right_snd
    [MeasurableSpace U] [StandardBorelSpace U]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv Y_rv P).toReal ≤
      (mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P).toReal := by
  have hle : mutualInfoRV U_rv Y_rv P ≤ mutualInfoRV U_rv (fun ω ↦ (X_rv ω, Y_rv ω)) P :=
    mutualInfoRV_comp_le hU (hX.prodMk hY) measurable_id measurable_snd
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_finite_right hU (hX.prodMk hY)) hle

/-- Unconditional residual chain-rule inequality:
$I(U; Y) \le I(U; X) + H(Y \mid X)$ for any standard Borel $U$ and finite-alphabet $(X, Y)$. -/
theorem toReal_mutualInfoRV_le_add_condEntropyRVReal
    [MeasurableSpace U] [StandardBorelSpace U]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV U_rv Y_rv P).toReal ≤
      (mutualInfoRV U_rv X_rv P).toReal + condEntropyRVReal Y_rv X_rv P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty U := ⟨U_rv (Classical.arbitrary Ω)⟩
  have : Nonempty X := ⟨X_rv (Classical.arbitrary Ω)⟩
  have : Nonempty Y := ⟨Y_rv (Classical.arbitrary Ω)⟩
  have : DiscreteMeasurableSpace X := discreteMeasurableSpace_of_finite
  have : DiscreteMeasurableSpace Y := discreteMeasurableSpace_of_finite
  linarith [toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV hU hX hY,
    toReal_mutualInfoRV_prod_right_eq_snd_add_condMutualInfoRV hU hX hY,
    ENNReal.toReal_nonneg (a := condMutualInfoRV U_rv X_rv Y_rv P),
    toReal_condMutualInfoRV_le_condEntropyRVReal_right hU hX hY]

/-- Information-transfer certificate (Lemma 2): if $I(U; X) \le \epsilon$, then
$I(U; Y) \le \mathsf{h}_\epsilon(X, Y) = \min\{H(Y), H(Y \mid X) + \epsilon\}$, without any
Markov condition on $(U, X, Y)$ and for any standard Borel random variable $U$. -/
theorem toReal_mutualInfoRV_le_residualInfoCertRV
    [MeasurableSpace U] [StandardBorelSpace U]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P)
    {ε : ℝ} (hε : (mutualInfoRV U_rv X_rv P).toReal ≤ ε) :
    (mutualInfoRV U_rv Y_rv P).toReal ≤ residualInfoCertRV X_rv Y_rv P ε :=
  le_min (toReal_mutualInfoRV_le_shannonEntropyRVReal_right hU hY)
    (by linarith [toReal_mutualInfoRV_le_add_condEntropyRVReal hU hX hY])

/-- Block information-transfer certificate (Lemma 2, block form): for arbitrary sample blocks
$X^n$ and $Y^n$ (not requiring independent coordinates) and any standard Borel $U$,
$I(U; X^n) \le \epsilon_n$ implies
$I(U; Y^n) \le \min\{H(Y^n), H(Y^n \mid X^n) + \epsilon_n\}$. -/
theorem toReal_mutualInfoRV_block_le_residualInfoCertRV
    [MeasurableSpace U] [StandardBorelSpace U]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} {U_rv : Ω → U} {X_seq : Fin n → Ω → X} {Y_seq : Fin n → Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U_rv P)
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P)
    {ε_n : ℝ} (hε : (mutualInfoRV U_rv (fun ω i ↦ X_seq i ω) P).toReal ≤ ε_n) :
    (mutualInfoRV U_rv (fun ω i ↦ Y_seq i ω) P).toReal ≤
      residualInfoCertRV (fun ω i ↦ X_seq i ω) (fun ω i ↦ Y_seq i ω) P ε_n :=
  toReal_mutualInfoRV_le_residualInfoCertRV hU (AEMeasurable.of_eval hX)
    (AEMeasurable.of_eval hY) hε

/-- Markov post-processing data-processing inequality for general standard Borel spaces: if
$I(U'; X \mid U) = 0$ (so $U' - U - X$ forms a Markov chain), then $I(U'; X) \le I(U; X)$. -/
theorem toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero
    [MeasurableSpace U] [StandardBorelSpace U]
    [MeasurableSpace U'] [StandardBorelSpace U'] [Nonempty U']
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    {U_rv : Ω → U} {U'_rv : Ω → U'} {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U_rv P) (hU' : AEMeasurable U'_rv P) (hX : AEMeasurable X_rv P)
    (hmarkov : condMutualInfoRV U'_rv X_rv U_rv P = 0) :
    (mutualInfoRV U'_rv X_rv P).toReal ≤ (mutualInfoRV U_rv X_rv P).toReal := by
  have h1 := mutualInfoRV_prod_right_eq_add hX hU' hU
  rw [condMutualInfoRV_comm hX hU' hU, hmarkov, add_zero] at h1
  have hle : mutualInfoRV U'_rv X_rv P ≤ mutualInfoRV U_rv X_rv P := by
    rw [mutualInfoRV_comm hU' hX, mutualInfoRV_comm hU hX, ← h1]
    exact mutualInfoRV_comp_le hX (hU'.prodMk hU) measurable_id measurable_fst
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_finite_right hU hX) hle

/-- Post-processing stability of the residual-information certificate: if $I(U; X) \le \epsilon$
and $U'$ is a randomized post-processing of $U$ satisfying $I(U'; X \mid U) = 0$, then
$I(U'; Y) \le \mathsf{h}_\epsilon(X, Y)$. -/
theorem toReal_mutualInfoRV_postprocess_le_residualInfoCertRV
    [MeasurableSpace U] [StandardBorelSpace U]
    [MeasurableSpace U'] [StandardBorelSpace U'] [Nonempty U']
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U_rv : Ω → U} {U'_rv : Ω → U'} {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U_rv P) (hU' : AEMeasurable U'_rv P)
    (hX : AEMeasurable X_rv P) (hY : AEMeasurable Y_rv P)
    {ε : ℝ} (hε : (mutualInfoRV U_rv X_rv P).toReal ≤ ε)
    (hmarkov : condMutualInfoRV U'_rv X_rv U_rv P = 0) :
    (mutualInfoRV U'_rv Y_rv P).toReal ≤ residualInfoCertRV X_rv Y_rv P ε :=
  toReal_mutualInfoRV_le_residualInfoCertRV hU' hX hY
    ((toReal_mutualInfoRV_le_of_condMutualInfoRV_eq_zero hU hU' hX hmarkov).trans hε)

end ChainRuleTransfer

end Papers.arxiv_2610_15847

end
