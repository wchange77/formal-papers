module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linara Adilova, Henning Petzka, Asja
   Fischer, Bernhard C. Geiger, "Geometric and Information Compression of Representations in
   Deep Learning", arXiv:2606.21593 (v1), https://arxiv.org/abs/2606.21593. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.InformationTheory.Entropy.ConditionalDifferential
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Geometric and Information Compression in Deep Learning

Core mathematical definitions from Linara Adilova, Henning Petzka, Asja Fischer, and Bernhard C.
Geiger, *Geometric and Information Compression of Representations in Deep Learning*
(`arXiv:2606.21593v1`), formulated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2606_21593.sigmoid`: alias for Mathlib's `Real.sigmoid`.
- `Papers.arxiv_2606_21593.hadamardProd`, `Papers.arxiv_2606_21593.dropoutRepresentation`:
  elementwise multiplicative continuous dropout representation $Z = f(X) \circ D(X)$.
- `Papers.arxiv_2606_21593.classMean`, `Papers.arxiv_2606_21593.classVariance`,
  `Papers.arxiv_2606_21593.ncStatistic`, `Papers.arxiv_2606_21593.geometricRegularizer`:
  Neural Collapse NC1 clustering statistic (`eq:NC`) and bounded `tanh` regularizer.
- `Papers.arxiv_2606_21593.cebExpectedVariationalKL`,
  `Papers.arxiv_2606_21593.doeMarginalEntropyEst`,
  `Papers.arxiv_2606_21593.doeCondEntropyEst`,
  `Papers.arxiv_2606_21593.doeMutualInfoEst`: Conditional Entropy Bottleneck (CEB) variational
  objective (`eq:ceb:variational`) and Difference-of-Entropies (DoE) cross-entropy estimators
  (`appendix.tex`).
- `Papers.arxiv_2606_21593.softplus`, `Papers.arxiv_2606_21593.logisticPDF`,
  `Papers.arxiv_2606_21593.factorizedLogisticPDF`,
  `Papers.arxiv_2606_21593.logisticBatchNLL`: diagonal factorized Logistic density (via
  `TauCeti.Probability.logisticPDFReal` and `Real.softplus`) and batch-averaged negative
  log-likelihood (`appendix.tex`).
- `Papers.arxiv_2606_21593.gaussianToyCondMI`: exact conditional mutual information
  $\log(1 + \sigma_z^2 / \sigma_n^2)$ for the two-dimensional Gaussian toy encoder (`appendix.tex`).
- `Papers.arxiv_2606_21593.minMaxNormalizedRank`,
  `Papers.arxiv_2606_21593.samplePearsonCorr`: min-max normalized ranks and sample Pearson
  correlation (via `ProbabilityTheory.empiricalCorrelation`) (`appendix.tex`).

## Source correspondence

- `methodology.tex`: `dropoutRepresentation`,
  `cebExpectedVariationalKL`, `classMean`, `classVariance`, `ncStatistic`, `geometricRegularizer`.
- `appendix.tex`: `minMaxNormalizedRank`, `samplePearsonCorr`,
  `doeMarginalEntropyEst`, `doeCondEntropyEst`, `doeMutualInfoEst`, `softplus`, `logisticPDF`,
  `factorizedLogisticPDF`, `logisticBatchNLL`, `gaussianToyCondMI`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2606_21593

section ActivationsAndDropout

/-- The standard logistic sigmoid activation function $\sigma(x) = (1 + e^{-x})^{-1}$, recalling
Mathlib's `Real.sigmoid`. -/
noncomputable abbrev sigmoid : ℝ → ℝ := Real.sigmoid

theorem sigmoid_def (x : ℝ) : sigmoid x = (1 + Real.exp (-x))⁻¹ :=
  Real.sigmoid_def x

theorem sigmoid_zero : sigmoid 0 = 2⁻¹ :=
  Real.sigmoid_zero

theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x :=
  Real.sigmoid_pos x

theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 :=
  Real.sigmoid_lt_one x

/-- Elementwise (Hadamard) product $(u \circ v)_i = u_i v_i$ on $\mathbb{R}^d$. -/
def hadamardProd {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ u i * v i

theorem hadamardProd_def {d : ℕ} (u v : Fin d → ℝ) :
    hadamardProd u v = fun i ↦ u i * v i := by rfl

@[simp, grind =]
theorem hadamardProd_apply {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) :
    hadamardProd u v i = u i * v i := by rfl

@[simp, grind =]
theorem hadamardProd_zero_left {d : ℕ} (v : Fin d → ℝ) :
    hadamardProd (0 : Fin d → ℝ) v = 0 := by
  ext i
  simp

@[simp, grind =]
theorem hadamardProd_zero_right {d : ℕ} (u : Fin d → ℝ) :
    hadamardProd u (0 : Fin d → ℝ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem hadamardProd_one_right {d : ℕ} (u : Fin d → ℝ) :
    hadamardProd u (fun _ ↦ 1) = u := by
  ext i
  simp

/-- Continuous multiplicative dropout representation $Z(\omega) = f(X(\omega)) \circ D(\omega)$
for a deterministic map $f : \mathbb{R}^n \to \mathbb{R}^d$, input random variable $X$, and
multiplicative noise $D$. -/
def dropoutRepresentation {Ω : Type*} {n d : ℕ}
    (f : (Fin n → ℝ) → (Fin d → ℝ)) (X : Ω → (Fin n → ℝ)) (D : Ω → (Fin d → ℝ)) :
    Ω → (Fin d → ℝ) :=
  fun ω ↦ hadamardProd (f (X ω)) (D ω)

theorem dropoutRepresentation_def {Ω : Type*} {n d : ℕ}
    (f : (Fin n → ℝ) → (Fin d → ℝ)) (X : Ω → (Fin n → ℝ)) (D : Ω → (Fin d → ℝ)) :
    dropoutRepresentation f X D = fun ω ↦ hadamardProd (f (X ω)) (D ω) := by rfl

@[simp, grind =]
theorem dropoutRepresentation_apply {Ω : Type*} {n d : ℕ}
    (f : (Fin n → ℝ) → (Fin d → ℝ)) (X : Ω → (Fin n → ℝ)) (D : Ω → (Fin d → ℝ))
    (ω : Ω) (i : Fin d) :
    dropoutRepresentation f X D ω i = f (X ω) i * D ω i := by rfl

end ActivationsAndDropout

section NeuralCollapse

/-- Class centroid $\mu_i = \frac{1}{K_i} \sum_{\ell=1}^{K_i} z_{i,\ell}$ in Euclidean space
$\mathbb{R}^d$ (guarding $K_i = 0$ via real division). -/
noncomputable def classMean {d : ℕ} (K : ℕ) (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((K : ℝ)⁻¹) • ∑ ℓ : Fin K, z ℓ

theorem classMean_def {d : ℕ} (K : ℕ) (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    classMean K z = ((K : ℝ)⁻¹) • ∑ ℓ : Fin K, z ℓ := by rfl

/-- Within-class variance
$\mathrm{Var}_i = \frac{1}{K_i} \sum_{\ell=1}^{K_i} \Vert \mu_i - z_{i,\ell} \Vert^2$
around the class centroid $\mu_i$. -/
noncomputable def classVariance {d : ℕ} (K : ℕ) (z : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ ℓ : Fin K, ‖classMean K z - z ℓ‖ ^ 2

theorem classVariance_def {d : ℕ} (K : ℕ) (z : Fin K → EuclideanSpace ℝ (Fin d)) :
    classVariance K z = ((K : ℝ)⁻¹) * ∑ ℓ : Fin K, ‖classMean K z - z ℓ‖ ^ 2 := by rfl

/-- Neural collapse (NC1) clustering statistic (`methodology.tex`, eq. `\eqref{eq:NC}`):
$$\mathrm{NC} = \frac{1}{c(c-1)} \sum_{i=1}^c \sum_{j=i+1}^c
  \frac{\mathrm{Var}_i + \mathrm{Var}_j}{\Vert \mu_i - \mu_j \Vert^2}.$$ -/
noncomputable def ncStatistic {c d : ℕ} (K : Fin c → ℕ)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((c : ℝ) * ((c : ℝ) - 1))⁻¹) *
    ∑ i : Fin c, ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ i < j),
      (classVariance (K i) (z i) + classVariance (K j) (z j)) /
        ‖classMean (K i) (z i) - classMean (K j) (z j)‖ ^ 2

theorem ncStatistic_def {c d : ℕ} (K : Fin c → ℕ)
    (z : ∀ i : Fin c, Fin (K i) → EuclideanSpace ℝ (Fin d)) :
    ncStatistic K z =
      (((c : ℝ) * ((c : ℝ) - 1))⁻¹) *
        ∑ i : Fin c, ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ i < j),
          (classVariance (K i) (z i) + classVariance (K j) (z j)) /
            ‖classMean (K i) (z i) - classMean (K j) (z j)‖ ^ 2 := by rfl

/-- Bounded geometric compression regularizer $\lambda \tanh(\alpha \, \mathrm{NC})$
(`methodology.tex`, Section `sec:methodology:regul`). -/
noncomputable def geometricRegularizer (lam alpha nc : ℝ) : ℝ :=
  lam * Real.tanh (alpha * nc)

theorem geometricRegularizer_def (lam alpha nc : ℝ) :
    geometricRegularizer lam alpha nc = lam * Real.tanh (alpha * nc) := by rfl

end NeuralCollapse

section VariationalAndDoE

/-- Expected Conditional Entropy Bottleneck (CEB) variational KL term
$\mathbb{E}_{(X,Y)}[D_{\mathrm{KL}}(e_{Z \mid X}(\cdot \mid X) \,\Vert\,
q_{Z \mid Y}(\cdot \mid Y))]$
for measurable forward encoder kernel `eZGivenX : α → Measure γ`, backward decoder kernel
`qZGivenY : β → Measure γ`, and joint data law `PXY : Measure (α × β)`
(`methodology.tex`, eq. `\eqref{eq:ceb:variational}`). -/
noncomputable def cebExpectedVariationalKL {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (eZGivenX : α → Measure γ) (qZGivenY : β → Measure γ) (PXY : Measure (α × β)) : ℝ≥0∞ :=
  ∫⁻ p : α × β, InformationTheory.klDiv (eZGivenX p.1) (qZGivenY p.2) ∂PXY

theorem cebExpectedVariationalKL_def {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (eZGivenX : α → Measure γ) (qZGivenY : β → Measure γ) (PXY : Measure (α × β)) :
    cebExpectedVariationalKL eZGivenX qZGivenY PXY =
      ∫⁻ p : α × β, InformationTheory.klDiv (eZGivenX p.1) (qZGivenY p.2) ∂PXY := by rfl

/-- Difference-of-Entropies (DoE) marginal entropy estimator defined directly as the marginal
negative cross-entropy
$\hat{H}(Z) = -\mathbb{E}_{p_Z}[\log (\mathrm{d}q_Z / \mathrm{d}m)]$
(`appendix.tex`, Section `Why DoE?`). -/
noncomputable def doeMarginalEntropyEst {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) : ℝ :=
  -∫ z, Real.log (qZ.rnDeriv m z).toReal ∂pZ

theorem doeMarginalEntropyEst_def {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) :
    doeMarginalEntropyEst m pZ qZ = -∫ z, Real.log (qZ.rnDeriv m z).toReal ∂pZ := by rfl

/-- Difference-of-Entropies (DoE) conditional entropy estimator defined directly as the
expected conditional negative cross-entropy
$\widehat{H}(Z \mid X) = -\mathbb{E}_{p_X \otimes p_{Z \mid X}}[\log
(\mathrm{d}q_{Z \mid X}(\cdot \mid X) / \mathrm{d}m)]$
(`appendix.tex`, Section `Why DoE?`). -/
noncomputable def doeCondEntropyEst {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m : Measure γ) (pX : Measure α) (pZGivenX qZGivenX : Kernel α γ) : ℝ :=
  -∫ x, ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x) ∂pX

theorem doeCondEntropyEst_def {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m : Measure γ) (pX : Measure α) (pZGivenX qZGivenX : Kernel α γ) :
    doeCondEntropyEst m pX pZGivenX qZGivenX =
      -∫ x, ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x) ∂pX := by rfl

/-- Difference-of-Entropies (DoE) mutual information estimator
$\hat{I}_{\mathrm{DoE}} = \hat{H}(Z) - \widehat{H}(Z \mid X)$
from the marginal cross-entropy estimator `doeMarginalEntropyEst` on marginal law
`pZGivenX ∘ₘ pX` and the conditional cross-entropy estimator `doeCondEntropyEst`
(`appendix.tex`, Section `Why DoE?`). -/
noncomputable def doeMutualInfoEst {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m qZ : Measure γ) (pX : Measure α) (pZGivenX qZGivenX : Kernel α γ) : ℝ :=
  doeMarginalEntropyEst m (pZGivenX ∘ₘ pX) qZ - doeCondEntropyEst m pX pZGivenX qZGivenX

theorem doeMutualInfoEst_def {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m qZ : Measure γ) (pX : Measure α) (pZGivenX qZGivenX : Kernel α γ) :
    doeMutualInfoEst m qZ pX pZGivenX qZGivenX =
      doeMarginalEntropyEst m (pZGivenX ∘ₘ pX) qZ -
        doeCondEntropyEst m pX pZGivenX qZGivenX := by rfl

/-- The softplus function $\mathrm{softplus}(u) = \log(1 + e^u)$, recalling `Real.softplus`
(`appendix.tex`, Section `Why DoE?`). -/
noncomputable abbrev softplus : ℝ → ℝ := Real.softplus

theorem softplus_def (u : ℝ) : softplus u = Real.log (1 + Real.exp u) :=
  Real.softplus_def u

theorem softplus_pos (u : ℝ) : 0 < softplus u :=
  Real.softplus_pos u

/-- One-dimensional Logistic probability density (`appendix.tex`, Section `Why DoE?`),
recalling `TauCeti.Probability.logisticPDFReal`: for $s > 0$,
$$p(y \mid \mu, s) = \frac{\exp(-(y - \mu)/s)}{s \left(1 + \exp(-(y - \mu)/s)\right)^2},$$
and $0$ for $s \le 0$. -/
noncomputable abbrev logisticPDF : ℝ → ℝ → ℝ → ℝ := TauCeti.Probability.logisticPDFReal

theorem logisticPDF_def (mu : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    logisticPDF mu s y =
      Real.exp (-((y - mu) / s)) / (s * (1 + Real.exp (-((y - mu) / s))) ^ 2) :=
  TauCeti.Probability.logisticPDFReal_of_pos hs mu y

theorem logisticPDF_pos (mu : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    0 < logisticPDF mu s y :=
  TauCeti.Probability.logisticPDFReal_pos hs mu y

/-- Factorized $d$-dimensional diagonal Logistic density
$p(y \mid \mu, s) = \prod_{i=1}^d p(y_i \mid \mu_i, s_i)$ (`appendix.tex`, Section `Why DoE?`). -/
noncomputable def factorizedLogisticPDF {d : ℕ} (mu s y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, logisticPDF (mu i) (s i) (y i)

theorem factorizedLogisticPDF_def {d : ℕ} (mu s y : Fin d → ℝ) :
    factorizedLogisticPDF mu s y = ∏ i : Fin d, logisticPDF (mu i) (s i) (y i) := by rfl

/-- Batch-averaged negative log-likelihood computed in the DoE logistic implementation
(`appendix.tex`, Section `Why DoE?`):
$$\mathcal{L}(Y) = \frac{1}{B} \sum_{b=1}^B \sum_{i=1}^d
  \Bigl(w_{b,i} + 2\,\mathrm{softplus}(-w_{b,i}) + \ln s_i\Bigr),
  \qquad w_{b,i} = \frac{Y_{b,i} - \mu_i}{s_i}.$$ -/
noncomputable def logisticBatchNLL {B d : ℕ} (mu s : Fin d → ℝ) (Y : Fin B → Fin d → ℝ) : ℝ :=
  ((B : ℝ)⁻¹) * ∑ b : Fin B, ∑ i : Fin d,
    let w := (Y b i - mu i) / s i
    w + 2 * softplus (-w) + Real.log (s i)

theorem logisticBatchNLL_def {B d : ℕ} (mu s : Fin d → ℝ) (Y : Fin B → Fin d → ℝ) :
    logisticBatchNLL mu s Y =
      ((B : ℝ)⁻¹) * ∑ b : Fin B, ∑ i : Fin d,
        let w := (Y b i - mu i) / s i
        w + 2 * softplus (-w) + Real.log (s i) := by rfl

end VariationalAndDoE

section ToyModelAndRanks

/-- Exact conditional mutual information $I(X; Z \mid Y) = \log(1 + \sigma_z^2 / \sigma_n^2)$
in the two-dimensional Gaussian toy encoder model (`appendix.tex`,
Section `sec:app:numerical_example`, eq. (11)). -/
noncomputable def gaussianToyCondMI (sigmaZSq sigmaNSq : ℝ) : ℝ :=
  Real.log (1 + sigmaZSq / sigmaNSq)

theorem gaussianToyCondMI_def (sigmaZSq sigmaNSq : ℝ) :
    gaussianToyCondMI sigmaZSq sigmaNSq = Real.log (1 + sigmaZSq / sigmaNSq) := by rfl

/-- Min-max normalization $\tilde{r}_i = \frac{r_i - r_{\min}}{r_{\max} - r_{\min}} \in [0, 1]$
of a rank vector $r : \mathrm{Fin}\, N \to \mathbb{R}$ (`appendix.tex`,
Section `sec:correlation_computation`). -/
noncomputable def minMaxNormalizedRank {N : ℕ} (r : Fin N → ℝ) (i : Fin N) : ℝ :=
  if hN : 0 < N then
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let rMin := Finset.univ.inf' hne r
    let rMax := Finset.univ.sup' hne r
    if rMax = rMin then 0 else (r i - rMin) / (rMax - rMin)
  else 0

theorem minMaxNormalizedRank_def {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    minMaxNormalizedRank r i =
      if hN : 0 < N then
        have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        let rMin := Finset.univ.inf' hne r
        let rMax := Finset.univ.sup' hne r
        if rMax = rMin then 0 else (r i - rMin) / (rMax - rMin)
      else 0 := by rfl

/-- Sample Pearson correlation coefficient between two real-valued observation vectors
$u, v : \mathrm{Fin}\, M \to \mathbb{R}$ (`appendix.tex`, Section `sec:correlation_computation`),
recalling `ProbabilityTheory.empiricalCorrelation` (returning `0` when $M = 0$ or either vector
is constant). -/
noncomputable abbrev samplePearsonCorr {M : ℕ} (u v : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.empiricalCorrelation u v

theorem samplePearsonCorr_def {M : ℕ} (u v : Fin M → ℝ) :
    samplePearsonCorr u v =
      ProbabilityTheory.sampleCovariance u v /
        (ProbabilityTheory.sampleStdDev u * ProbabilityTheory.sampleStdDev v) :=
  ProbabilityTheory.empiricalCorrelation_def u v

end ToyModelAndRanks

end Papers.arxiv_2606_21593
