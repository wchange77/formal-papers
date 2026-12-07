module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Emma Hart, Julianne Chung,
   Bas Peters, Eldad Haber, "Paired Autoencoders for Likelihood-free Estimation in Inverse
   Problems", arXiv:2405.13220 (v1), https://arxiv.org/abs/2405.13220v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Autoencoder
public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Inverse Problem Preliminaries and Paired Autoencoder Architecture

This module formalizes the inverse-problem mathematical preliminaries (Section 2) and the paired
autoencoder architecture (Section 3.1 and Figure 1) from Matthias Chung, Emma Hart, Julianne Chung,
Bas Peters, and Eldad Haber, *Paired Autoencoders for Likelihood-free Estimation in Inverse
Problems* (`arXiv:2405.13220v1`), under standard Lean axioms.

## Main declarations

- **Section 2 (`forward`, `regopt`, `qdec`, `regoptz`)**: `forwardObservation`,
  `regLeastSquaresObj`, `basicInversionObj`, `IsRegLeastSquaresMinimizer`,
  `isRegLeastSquaresMinimizer_iff_isMinOn`, `negLogGaussianLikelihood_eq_regLeastSquaresObj`,
  `isRegLeastSquaresMinimizer_iff_isMinOn_negLogGaussian`, `decodeParam`,
  `latentRegLeastSquaresObj`, `IsLatentRegLeastSquaresMinimizer`, `gaussianLatentRegularizer`, and
  `two_mul_negLogGaussianPrior_eq_gaussianLatentRegularizer`.
- **Section 3.1 & Figure 1 (`AE`, `MAE`, `allEq`, `encoders`, `decoders`, `fig:pair`,
  `connections`, `lfe`)**: `PairedAutoencoder`, `PairedAutoencoder.ofSharedLatent`,
  `PairedAutoencoderParams`, `PairedAutoencoderFamily`, `PairedAutoencoder.encodeModel`,
  `PairedAutoencoder.encodeData`, `PairedAutoencoder.autoencodeModel`,
  `PairedAutoencoder.autoencodeData`, `PairedAutoencoder.latentForward`,
  `PairedAutoencoder.latentInverse`, `PairedAutoencoder.surrogateForward`,
  `PairedAutoencoder.surrogateInverse`, `PairedAutoencoder.reconstructedObs`,
  `PairedAutoencoder.surrogateForward_eq_of_exact_diagram`,
  `PairedAutoencoder.surrogateInverse_eq_of_exact_diagram`, and `ReducedOrder.Autoencoder`
  bridges (`PairedAutoencoder.toModelAutoencoder`, `PairedAutoencoder.toDataAutoencoder`,
  `PairedAutoencoder.ofReducedOrderAutoencoders`).

## Source correspondence

- `\label{forward}`, `\label{regoptz}` (Section 2,
  Eqs. (1)–(4)): `forwardObservation`, `regLeastSquaresObj`, `basicInversionObj`,
  `IsRegLeastSquaresMinimizer`, `negLogGaussianLikelihood_eq_regLeastSquaresObj`, `decodeParam`,
  `latentRegLeastSquaresObj`, `IsLatentRegLeastSquaresMinimizer`, `gaussianLatentRegularizer`,
  `two_mul_negLogGaussianPrior_eq_gaussianLatentRegularizer`.
- `\label{AE}`, `\label{lfe}` (Section 3.1, Eqs. (5a)–(7), Figure 1):
  `PairedAutoencoder`, `PairedAutoencoder.ofSharedLatent`, `PairedAutoencoderParams`,
  `PairedAutoencoderFamily`, `PairedAutoencoder.encodeModel`, `PairedAutoencoder.encodeData`,
  `PairedAutoencoder.autoencodeModel`, `PairedAutoencoder.autoencodeData`,
  `PairedAutoencoder.latentForward`, `PairedAutoencoder.latentInverse`,
  `PairedAutoencoder.surrogateForward`, `PairedAutoencoder.surrogateInverse`,
  `PairedAutoencoder.reconstructedObs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_13220

open PaperLib
open scoped BigOperators

/-! ## Section 2: Mathematical Preliminaries -/

section MathematicalPreliminaries
variable {Q B Z_q Θ_d : Type*}

/-- Forward observation model with additive noise $\mathbf{b} = F(\mathbf{q}) +
\boldsymbol{\varepsilon}$. -/
def forwardObservation [Add B] (F : Q → B) (q : Q) (ε : B) : B := F q + ε

theorem forwardObservation_def [Add B] (F : Q → B) (q : Q) (ε : B) :
    forwardObservation F q ε = F q + ε := by
  rw [forwardObservation]

@[simp, grind =] theorem forwardObservation_apply [Add B] (F : Q → B) (q : Q) (ε : B) :
    forwardObservation F q ε = F q + ε := by
  rw [forwardObservation]

/-- Under $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$, the misfit $F(\mathbf{q}) -
\mathbf{b}$ equals $-\boldsymbol{\varepsilon}$. -/
theorem sub_eq_neg_of_forwardObservation [AddCommGroup B] {F : Q → B} {q : Q} {ε b : B}
    (hb : b = forwardObservation F q ε) : F q - b = -ε := by
  rw [hb, forwardObservation_apply, sub_add_cancel_left]

/-- Under $\mathbf{b} = F(\mathbf{q}) + \boldsymbol{\varepsilon}$, the misfit norm
$\|F(\mathbf{q}) - \mathbf{b}\|$ equals $\|\boldsymbol{\varepsilon}\|$. -/
theorem norm_sub_eq_of_forwardObservation [SeminormedAddCommGroup B] {F : Q → B} {q : Q}
    {ε b : B} (hb : b = forwardObservation F q ε) : ‖F q - b‖ = ‖ε‖ := by
  rw [sub_eq_neg_of_forwardObservation hb, norm_neg]

/-- Regularized least-squares objective
$\frac{1}{2\sigma^2} \|F(\mathbf{q}) - \mathbf{b}\|^2 + R(\mathbf{q})$. -/
noncomputable def regLeastSquaresObj [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) (q : Q) : ℝ := 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 + R q

theorem regLeastSquaresObj_def [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) (q : Q) :
    regLeastSquaresObj F R σ b q = 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 + R q := by
  rw [regLeastSquaresObj]

@[simp, grind =] theorem regLeastSquaresObj_apply [SeminormedAddCommGroup B] (F : Q → B)
    (R : Q → ℝ) (σ : ℝ) (b : B) (q : Q) :
    regLeastSquaresObj F R σ b q = 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 + R q := by
  rw [regLeastSquaresObj]

/-- The regularized least-squares objective is non-negative whenever $0 \le R(\mathbf{q})$. -/
theorem regLeastSquaresObj_nonneg [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) (q : Q) (hR : 0 ≤ R q) : 0 ≤ regLeastSquaresObj F R σ b q := by
  rw [regLeastSquaresObj_apply]; positivity

/-- At an exact data fit $F(\mathbf{q}) = \mathbf{b}$, the objective reduces to $R(\mathbf{q})$. -/
theorem regLeastSquaresObj_exact_fit [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) {q : Q} (h : F q = b) : regLeastSquaresObj F R σ b q = R q := by
  simp [h]

/-- For $\sigma \neq 0$ and $0 \le R(\mathbf{q})$, the regularized least-squares objective
vanishes if and only if $F(\mathbf{q}) = \mathbf{b}$ and $R(\mathbf{q}) = 0$. -/
theorem regLeastSquaresObj_eq_zero_iff [NormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (b : B) (q : Q) (hR : 0 ≤ R q) :
    regLeastSquaresObj F R σ b q = 0 ↔ F q = b ∧ R q = 0 := by
  rw [regLeastSquaresObj_apply]
  have hc : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h1 : 0 ≤ 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 := by positivity
  refine ⟨fun h ↦ ?_, fun ⟨hF, hr⟩ ↦ by simp [hF, hr]⟩
  have hmis : 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 = 0 := by linarith
  have hnorm : ‖F q - b‖ ^ 2 = 0 := (mul_eq_zero.mp hmis).resolve_left hc.ne'
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)), by linarith⟩

/-- Unregularized basic inversion (BI) objective
$\frac{1}{2\sigma^2} \|F(\mathbf{q}) - \mathbf{b}\|^2$. -/
noncomputable def basicInversionObj [SeminormedAddCommGroup B] (F : Q → B) (σ : ℝ) (b : B)
    (q : Q) : ℝ := regLeastSquaresObj F (fun _ ↦ 0) σ b q

theorem basicInversionObj_def [SeminormedAddCommGroup B] (F : Q → B) (σ : ℝ) (b : B) (q : Q) :
    basicInversionObj F σ b q = regLeastSquaresObj F (fun _ ↦ 0) σ b q := by
  rw [basicInversionObj]

@[simp, grind =] theorem basicInversionObj_apply [SeminormedAddCommGroup B] (F : Q → B) (σ : ℝ)
    (b : B) (q : Q) : basicInversionObj F σ b q = 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 := by
  rw [basicInversionObj, regLeastSquaresObj_apply, add_zero]

theorem basicInversionObj_eq_regLeastSquaresObj_zero [SeminormedAddCommGroup B] (F : Q → B)
    (σ : ℝ) (b : B) (q : Q) :
    basicInversionObj F σ b q = regLeastSquaresObj F (fun _ ↦ 0) σ b q :=
  basicInversionObj_def F σ b q

/-- The unregularized basic inversion objective is always non-negative. -/
theorem basicInversionObj_nonneg [SeminormedAddCommGroup B] (F : Q → B) (σ : ℝ) (b : B) (q : Q) :
    0 ≤ basicInversionObj F σ b q := by
  rw [basicInversionObj_eq_regLeastSquaresObj_zero]
  exact regLeastSquaresObj_nonneg F (fun _ ↦ 0) σ b q le_rfl

/-- For $\sigma \neq 0$, the basic inversion objective vanishes iff $F(\mathbf{q}) = \mathbf{b}$. -/
theorem basicInversionObj_eq_zero_iff [NormedAddCommGroup B] (F : Q → B) {σ : ℝ} (hσ : σ ≠ 0)
    (b : B) (q : Q) : basicInversionObj F σ b q = 0 ↔ F q = b := by
  simpa [basicInversionObj_def] using regLeastSquaresObj_eq_zero_iff F (fun _ ↦ 0) hσ b q le_rfl

/-- Global minimizer predicate for the regularized least-squares optimization problem. -/
def IsRegLeastSquaresMinimizer [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) (q_hat : Q) : Prop :=
  ∀ q : Q, regLeastSquaresObj F R σ b q_hat ≤ regLeastSquaresObj F R σ b q

theorem IsRegLeastSquaresMinimizer_def [SeminormedAddCommGroup B] (F : Q → B) (R : Q → ℝ)
    (σ : ℝ) (b : B) (q_hat : Q) :
    IsRegLeastSquaresMinimizer F R σ b q_hat =
      (∀ q : Q, regLeastSquaresObj F R σ b q_hat ≤ regLeastSquaresObj F R σ b q) := by
  rw [IsRegLeastSquaresMinimizer]

@[simp, grind =] theorem IsRegLeastSquaresMinimizer_iff [SeminormedAddCommGroup B] (F : Q → B)
    (R : Q → ℝ) (σ : ℝ) (b : B) (q_hat : Q) :
    IsRegLeastSquaresMinimizer F R σ b q_hat ↔
      ∀ q : Q, regLeastSquaresObj F R σ b q_hat ≤ regLeastSquaresObj F R σ b q := by
  rw [IsRegLeastSquaresMinimizer]

theorem IsRegLeastSquaresMinimizer.le [SeminormedAddCommGroup B] {F : Q → B} {R : Q → ℝ}
    {σ : ℝ} {b : B} {q_hat : Q} (h : IsRegLeastSquaresMinimizer F R σ b q_hat) (q : Q) :
    regLeastSquaresObj F R σ b q_hat ≤ regLeastSquaresObj F R σ b q :=
  (IsRegLeastSquaresMinimizer_iff F R σ b q_hat).mp h q

/-- Equivalence with Mathlib's global `IsMinOn` minimizer predicate. -/
theorem isRegLeastSquaresMinimizer_iff_isMinOn [SeminormedAddCommGroup B] (F : Q → B)
    (R : Q → ℝ) (σ : ℝ) (b : B) (q_hat : Q) :
    IsRegLeastSquaresMinimizer F R σ b q_hat ↔
      IsMinOn (regLeastSquaresObj F R σ b) Set.univ q_hat := by
  simp [IsRegLeastSquaresMinimizer_iff, IsMinOn, IsMinFilter]

/-- Equivalence with Mathlib's `IsLeast` range-minimum predicate. -/
theorem isRegLeastSquaresMinimizer_iff_isLeast [SeminormedAddCommGroup B] (F : Q → B)
    (R : Q → ℝ) (σ : ℝ) (b : B) (q_hat : Q) :
    IsRegLeastSquaresMinimizer F R σ b q_hat ↔
      IsLeast (Set.range (regLeastSquaresObj F R σ b)) (regLeastSquaresObj F R σ b q_hat) := by
  rw [IsRegLeastSquaresMinimizer_iff]
  refine ⟨fun h ↦ ⟨⟨q_hat, rfl⟩, fun y ⟨q, hq⟩ ↦ hq ▸ h q⟩, fun h q ↦ h.2 ⟨q, rfl⟩⟩

/-- Any parameter achieving an exact fit $F(\widehat{\mathbf{q}}) = \mathbf{b}$ and minimizing $R$
is a global minimizer of the regularized least-squares objective. -/
theorem isRegLeastSquaresMinimizer_of_exact_fit [SeminormedAddCommGroup B] {F : Q → B}
    {R : Q → ℝ} (σ : ℝ) {b : B} {q_hat : Q} (hfit : F q_hat = b)
    (hR : ∀ q : Q, R q_hat ≤ R q) : IsRegLeastSquaresMinimizer F R σ b q_hat := by
  rw [IsRegLeastSquaresMinimizer_iff]
  intro q; rw [regLeastSquaresObj_exact_fit F R σ b hfit, regLeastSquaresObj_apply]
  have hmis : 0 ≤ 1 / (2 * σ ^ 2) * ‖F q - b‖ ^ 2 := by positivity
  linarith [hR q]

/-- Under i.i.d. Gaussian noise $\boldsymbol{\varepsilon} \sim \mathcal{N}(\mathbf{0},
\sigma^2 \mathbf{I})$ ($\sigma > 0$), the negative log-likelihood $-\log p(\mathbf{b} \mid
\mathbf{q})$ equals $\frac{1}{2\sigma^2} \|F(\mathbf{q}) - \mathbf{b}\|^2$ plus the constant
$\frac{m}{2}\log(2\pi\sigma^2)$. -/
theorem negLogGaussianLikelihood_eq_regLeastSquaresObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Q → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) (b : EuclideanSpace ℝ ι) (q : Q) :
    -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))
        (b - F q)) =
      regLeastSquaresObj F (fun _ ↦ (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2))
        σ b q := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpdf := ProbabilityTheory.multivariateGaussianPDFReal_smul_one
    (0 : EuclideanSpace ℝ ι) hσ2 (b - F q)
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [hpdf, sub_zero, Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hpi, Real.log_exp, norm_sub_rev b (F q), regLeastSquaresObj_apply]
  ring

/-- Consequently, for $\sigma > 0$, minimizing the MAP negative log-posterior
$-\log p(\mathbf{b} \mid \mathbf{q}) + R(\mathbf{q})$ is equivalent to
`IsRegLeastSquaresMinimizer F R σ b q_hat`. -/
theorem isRegLeastSquaresMinimizer_iff_isMinOn_negLogGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (F : Q → EuclideanSpace ℝ ι) (R : Q → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (b : EuclideanSpace ℝ ι) (q_hat : Q) :
    IsMinOn (fun q ↦
        -Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
            (σ ^ 2 • (1 : Matrix ι ι ℝ)) (b - F q)) + R q) Set.univ q_hat ↔
      IsRegLeastSquaresMinimizer F R σ b q_hat := by
  rw [isRegLeastSquaresMinimizer_iff_isMinOn]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, true_imp_iff,
    negLogGaussianLikelihood_eq_regLeastSquaresObj F hσ b, regLeastSquaresObj_apply]
  constructor <;> intro h q <;> have hq := h q <;> linarith

/-- Parameterized decoder representation
$\mathbf{q} = D_q(\mathbf{z}_q; \boldsymbol{\theta}_q^d)$. -/
def decodeParam (D_q : Z_q → Θ_d → Q) (z_q : Z_q) (θ_d : Θ_d) : Q := D_q z_q θ_d

theorem decodeParam_def (D_q : Z_q → Θ_d → Q) (z_q : Z_q) (θ_d : Θ_d) :
    decodeParam D_q z_q θ_d = D_q z_q θ_d := by
  rw [decodeParam]

@[simp, grind =] theorem decodeParam_apply (D_q : Z_q → Θ_d → Q) (z_q : Z_q) (θ_d : Θ_d) :
    decodeParam D_q z_q θ_d = D_q z_q θ_d := by
  rw [decodeParam]

/-- Latent-space regularized least-squares objective
$\frac{1}{2\sigma^2} \|F(D_q(\mathbf{z}_q)) - \mathbf{b}\|^2 + R_q(\mathbf{z}_q)$. -/
noncomputable def latentRegLeastSquaresObj [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_q : Z_q) : ℝ :=
  1 / (2 * σ ^ 2) * ‖F (D_q z_q) - b‖ ^ 2 + R_q z_q

theorem latentRegLeastSquaresObj_def [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_q : Z_q) :
    latentRegLeastSquaresObj F D_q R_q σ b z_q =
      1 / (2 * σ ^ 2) * ‖F (D_q z_q) - b‖ ^ 2 + R_q z_q := by
  rw [latentRegLeastSquaresObj]

@[simp, grind =] theorem latentRegLeastSquaresObj_apply [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_q : Z_q) :
    latentRegLeastSquaresObj F D_q R_q σ b z_q =
      1 / (2 * σ ^ 2) * ‖F (D_q z_q) - b‖ ^ 2 + R_q z_q := by
  rw [latentRegLeastSquaresObj]

/-- The latent regularized objective coincides with `regLeastSquaresObj` for $F \circ D_q$. -/
theorem latentRegLeastSquaresObj_eq_regLeastSquaresObj [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_q : Z_q) :
    latentRegLeastSquaresObj F D_q R_q σ b z_q =
      regLeastSquaresObj (F ∘ D_q) R_q σ b z_q := by
  rw [latentRegLeastSquaresObj_apply, regLeastSquaresObj_apply, Function.comp_apply]

/-- The latent regularized objective is non-negative whenever $0 \le R_q(\mathbf{z}_q)$. -/
theorem latentRegLeastSquaresObj_nonneg [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_q : Z_q) (hR : 0 ≤ R_q z_q) :
    0 ≤ latentRegLeastSquaresObj F D_q R_q σ b z_q := by
  rw [latentRegLeastSquaresObj_eq_regLeastSquaresObj]
  exact regLeastSquaresObj_nonneg (F ∘ D_q) R_q σ b z_q hR

/-- Global minimizer predicate for the latent-space regularized least-squares problem. -/
def IsLatentRegLeastSquaresMinimizer [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_hat : Z_q) : Prop :=
  ∀ z_q : Z_q, latentRegLeastSquaresObj F D_q R_q σ b z_hat ≤
    latentRegLeastSquaresObj F D_q R_q σ b z_q

theorem IsLatentRegLeastSquaresMinimizer_def [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_hat : Z_q) :
    IsLatentRegLeastSquaresMinimizer F D_q R_q σ b z_hat =
      (∀ z_q : Z_q, latentRegLeastSquaresObj F D_q R_q σ b z_hat ≤
        latentRegLeastSquaresObj F D_q R_q σ b z_q) := by
  rw [IsLatentRegLeastSquaresMinimizer]

@[simp, grind =] theorem IsLatentRegLeastSquaresMinimizer_iff [SeminormedAddCommGroup B]
    (F : Q → B) (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_hat : Z_q) :
    IsLatentRegLeastSquaresMinimizer F D_q R_q σ b z_hat ↔
      ∀ z_q : Z_q, latentRegLeastSquaresObj F D_q R_q σ b z_hat ≤
        latentRegLeastSquaresObj F D_q R_q σ b z_q := by
  rw [IsLatentRegLeastSquaresMinimizer]

/-- Latent regularized optimality is equivalent to regularized optimality for $F \circ D_q$. -/
theorem IsLatentRegLeastSquaresMinimizer_iff_isRegLeastSquaresMinimizer
    [SeminormedAddCommGroup B] (F : Q → B) (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B)
    (z_hat : Z_q) :
    IsLatentRegLeastSquaresMinimizer F D_q R_q σ b z_hat ↔
      IsRegLeastSquaresMinimizer (F ∘ D_q) R_q σ b z_hat := by
  simp only [IsLatentRegLeastSquaresMinimizer_iff, IsRegLeastSquaresMinimizer_iff,
    latentRegLeastSquaresObj_eq_regLeastSquaresObj]

theorem isLatentRegLeastSquaresMinimizer_iff_isMinOn [SeminormedAddCommGroup B] (F : Q → B)
    (D_q : Z_q → Q) (R_q : Z_q → ℝ) (σ : ℝ) (b : B) (z_hat : Z_q) :
    IsLatentRegLeastSquaresMinimizer F D_q R_q σ b z_hat ↔
      IsMinOn (latentRegLeastSquaresObj F D_q R_q σ b) Set.univ z_hat := by
  simp [IsLatentRegLeastSquaresMinimizer_iff, IsMinOn, IsMinFilter]

/-- Gaussian latent prior regularizer $R_q(\mathbf{z}_q) = \frac{1}{\lambda^2} \|\mathbf{z}_q\|^2$
associated with $\mathbf{z}_q \sim \mathcal{N}(\mathbf{0}, \lambda^2 \mathbf{I})$. -/
noncomputable def gaussianLatentRegularizer [SeminormedAddCommGroup Z_q] (l : ℝ)
    (z_q : Z_q) : ℝ := 1 / l ^ 2 * ‖z_q‖ ^ 2

theorem gaussianLatentRegularizer_def [SeminormedAddCommGroup Z_q] (l : ℝ) (z_q : Z_q) :
    gaussianLatentRegularizer l z_q = 1 / l ^ 2 * ‖z_q‖ ^ 2 := by
  rw [gaussianLatentRegularizer]

@[simp, grind =] theorem gaussianLatentRegularizer_apply [SeminormedAddCommGroup Z_q] (l : ℝ)
    (z_q : Z_q) : gaussianLatentRegularizer l z_q = 1 / l ^ 2 * ‖z_q‖ ^ 2 := by
  rw [gaussianLatentRegularizer]

/-- The Gaussian latent regularizer is non-negative. -/
theorem gaussianLatentRegularizer_nonneg [SeminormedAddCommGroup Z_q] (l : ℝ) (z_q : Z_q) :
    0 ≤ gaussianLatentRegularizer l z_q := by rw [gaussianLatentRegularizer_apply]; positivity

theorem gaussianLatentRegularizer_zero [SeminormedAddCommGroup Z_q] (l : ℝ) :
    gaussianLatentRegularizer l (0 : Z_q) = 0 := by simp

/-- For $\lambda \neq 0$, the Gaussian latent regularizer vanishes iff $\mathbf{z}_q = 0$. -/
theorem gaussianLatentRegularizer_eq_zero_iff [NormedAddCommGroup Z_q] {l : ℝ} (hl : l ≠ 0)
    (z_q : Z_q) : gaussianLatentRegularizer l z_q = 0 ↔ z_q = 0 := by
  rw [gaussianLatentRegularizer_apply]
  have h1 : 1 / l ^ 2 ≠ 0 := one_div_ne_zero (pow_ne_zero 2 hl)
  rw [mul_eq_zero, or_iff_right h1, sq_eq_zero_iff, norm_eq_zero]

/-- Twice the negative log prior density of $\mathcal{N}(\mathbf{0}, \lambda^2 \mathbf{I})$
equals `gaussianLatentRegularizer l z_q` plus the constant $d \log(2\pi\lambda^2)$. -/
theorem two_mul_negLogGaussianPrior_eq_gaussianLatentRegularizer {ι : Type*} [Fintype ι]
    [DecidableEq ι] {l : ℝ} (hl : 0 < l) (z_q : EuclideanSpace ℝ ι) :
    2 * (-Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0
        (l ^ 2 • (1 : Matrix ι ι ℝ)) z_q)) =
      gaussianLatentRegularizer l z_q + (Fintype.card ι : ℝ) * Real.log (2 * Real.pi * l ^ 2) := by
  have hl2 : 0 < l ^ 2 := sq_pos_of_pos hl
  have hpdf := ProbabilityTheory.multivariateGaussianPDFReal_smul_one
    (0 : EuclideanSpace ℝ ι) hl2 z_q
  have hpi : 0 < 2 * Real.pi * l ^ 2 := by positivity
  rw [hpdf, sub_zero, Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hpi, Real.log_exp, gaussianLatentRegularizer_apply]
  ring

/-- The latent regularized objective with Gaussian prior regularization is non-negative. -/
theorem latentRegLeastSquaresObj_gaussian_nonneg [SeminormedAddCommGroup B]
    [SeminormedAddCommGroup Z_q] (F : Q → B) (D_q : Z_q → Q) (l σ : ℝ) (b : B) (z_q : Z_q) :
    0 ≤ latentRegLeastSquaresObj F D_q (gaussianLatentRegularizer l) σ b z_q :=
  latentRegLeastSquaresObj_nonneg F D_q (gaussianLatentRegularizer l) σ b z_q
    (gaussianLatentRegularizer_nonneg l z_q)

end MathematicalPreliminaries

/-! ## Section 3.1: Paired Autoencoders for Likelihood-Free Estimation -/

/-- A paired autoencoder architecture connecting model space $\mathcal{Q}$ and data space
$\mathcal{B}$ through normed latent spaces $\mathcal{Z}_q$ and $\mathcal{Z}_b$ via six learned
components: $(E_q, D_q, E_b, D_b, \mathbf{M}, \mathbf{M}^\dagger)$. -/
@[ext]
structure PairedAutoencoder (Q B Z_q Z_b : Type*)
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b] where
  /-- Encoder mapping model parameters $\mathbf{q} \in \mathcal{Q}$ to $\mathcal{Z}_q$. -/
  E_q : Q → Z_q
  /-- Decoder mapping latent model variables $\mathbf{z}_q \in \mathcal{Z}_q$ to $\mathcal{Q}$. -/
  D_q : Z_q → Q
  /-- Encoder mapping observed data $\mathbf{b} \in \mathcal{B}$ to $\mathcal{Z}_b$. -/
  E_b : B → Z_b
  /-- Decoder mapping latent data variables $\mathbf{z}_b \in \mathcal{Z}_b$ to $\mathcal{B}$. -/
  D_b : Z_b → B
  /-- Continuous linear latent forward operator $\mathbf{M} : \mathcal{Z}_q \to \mathcal{Z}_b$. -/
  M : Z_q →L[ℝ] Z_b
  /-- Continuous linear latent inverse operator $\mathbf{M}^\dagger : \mathcal{Z}_b \to
  \mathcal{Z}_q$. -/
  M_dag : Z_b →L[ℝ] Z_q

/-- Parameter bundle $\boldsymbol{\theta} = [\boldsymbol{\theta}_q^{\mathrm{e}};
\boldsymbol{\theta}_b^{\mathrm{e}}; \boldsymbol{\theta}_q^{\mathrm{d}};
\boldsymbol{\theta}_b^{\mathrm{d}}; \mathbf{M}; \mathbf{M}^\dagger]^\top$ for training
a parameterized paired autoencoder family. -/
@[ext]
structure PairedAutoencoderParams (Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b : Type*)
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b] where
  /-- Model encoder parameters $\boldsymbol{\theta}_q^{\mathrm{e}}$. -/
  theta_qe : Θ_qe
  /-- Data encoder parameters $\boldsymbol{\theta}_b^{\mathrm{e}}$. -/
  theta_be : Θ_be
  /-- Model decoder parameters $\boldsymbol{\theta}_q^{\mathrm{d}}$. -/
  theta_qd : Θ_qd
  /-- Data decoder parameters $\boldsymbol{\theta}_b^{\mathrm{d}}$. -/
  theta_bd : Θ_bd
  /-- Linear latent forward operator $\mathbf{M} : \mathcal{Z}_q \to \mathcal{Z}_b$. -/
  M : Z_q →L[ℝ] Z_b
  /-- Linear latent inverse operator $\mathbf{M}^\dagger : \mathcal{Z}_b \to \mathcal{Z}_q$. -/
  M_dag : Z_b →L[ℝ] Z_q

/-- Parameterized paired autoencoder family $(E_q(\cdot; \boldsymbol{\theta}_q^{\mathrm{e}}),
D_q(\cdot; \boldsymbol{\theta}_q^{\mathrm{d}}), E_b(\cdot; \boldsymbol{\theta}_b^{\mathrm{e}}),
D_b(\cdot; \boldsymbol{\theta}_b^{\mathrm{d}}))$ realizing a `PairedAutoencoder` at each
parameter choice $\boldsymbol{\theta}$. -/
@[ext]
structure PairedAutoencoderFamily (Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*) where
  /-- Parameterized model encoder $E_q(\cdot; \boldsymbol{\theta}_q^{\mathrm{e}})$. -/
  E_q : Q → Θ_qe → Z_q
  /-- Parameterized model decoder $D_q(\cdot; \boldsymbol{\theta}_q^{\mathrm{d}})$. -/
  D_q : Z_q → Θ_qd → Q
  /-- Parameterized data encoder $E_b(\cdot; \boldsymbol{\theta}_b^{\mathrm{e}})$. -/
  E_b : B → Θ_be → Z_b
  /-- Parameterized data decoder $D_b(\cdot; \boldsymbol{\theta}_b^{\mathrm{d}})$. -/
  D_b : Z_b → Θ_bd → B

/-- Instantiate a concrete `PairedAutoencoder` from a `PairedAutoencoderFamily` at parameter
vector $\boldsymbol{\theta}$. -/
def PairedAutoencoderFamily.realize {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    PairedAutoencoder Q B Z_q Z_b where
  E_q := fun q ↦ fam.E_q q θ.theta_qe
  D_q := fun z_q ↦ decodeParam fam.D_q z_q θ.theta_qd
  E_b := fun b ↦ fam.E_b b θ.theta_be
  D_b := fun z_b ↦ fam.D_b z_b θ.theta_bd
  M := θ.M
  M_dag := θ.M_dag

@[simp] theorem PairedAutoencoderFamily.realize_E_q
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) (q : Q) :
    (fam.realize θ).E_q q = fam.E_q q θ.theta_qe := by
  rw [PairedAutoencoderFamily.realize]

@[simp] theorem PairedAutoencoderFamily.realize_D_q
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) (z_q : Z_q) :
    (fam.realize θ).D_q z_q = fam.D_q z_q θ.theta_qd := by
  rw [PairedAutoencoderFamily.realize]; dsimp only; rw [decodeParam_apply]

@[simp] theorem PairedAutoencoderFamily.realize_E_b
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) (b : B) :
    (fam.realize θ).E_b b = fam.E_b b θ.theta_be := by
  rw [PairedAutoencoderFamily.realize]

@[simp] theorem PairedAutoencoderFamily.realize_D_b
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) (z_b : Z_b) :
    (fam.realize θ).D_b z_b = fam.D_b z_b θ.theta_bd := by
  rw [PairedAutoencoderFamily.realize]

@[simp] theorem PairedAutoencoderFamily.realize_M
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    (fam.realize θ).M = θ.M := by
  rw [PairedAutoencoderFamily.realize]

@[simp] theorem PairedAutoencoderFamily.realize_M_dag
    {Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd : Type*}
    [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
    [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
    (fam : PairedAutoencoderFamily Q B Z_q Z_b Θ_qe Θ_be Θ_qd Θ_bd)
    (θ : PairedAutoencoderParams Θ_qe Θ_be Θ_qd Θ_bd Z_q Z_b) :
    (fam.realize θ).M_dag = θ.M_dag := by
  rw [PairedAutoencoderFamily.realize]

namespace PairedAutoencoder

section Architecture
variable {Q B Z_q Z_b Z : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Shared-latent paired autoencoder with $\mathcal{Z}_q = \mathcal{Z}_b = \mathcal{Z}$ and
$\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$. -/
def ofSharedLatent (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) :
    PairedAutoencoder Q B Z Z where
  E_q := E_q
  D_q := D_q
  E_b := E_b
  D_b := D_b
  M := ContinuousLinearMap.id ℝ Z
  M_dag := ContinuousLinearMap.id ℝ Z

theorem ofSharedLatent_def (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z) (D_b : Z → B) :
    ofSharedLatent E_q D_q E_b D_b =
      { E_q := E_q, D_q := D_q, E_b := E_b, D_b := D_b,
        M := ContinuousLinearMap.id ℝ Z, M_dag := ContinuousLinearMap.id ℝ Z } := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_E_q (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).E_q = E_q := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_D_q (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).D_q = D_q := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_E_b (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).E_b = E_b := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_D_b (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).D_b = D_b := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_M (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).M = ContinuousLinearMap.id ℝ Z := by
  rw [ofSharedLatent]

@[simp, grind =] theorem ofSharedLatent_M_dag (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) : (ofSharedLatent E_q D_q E_b D_b).M_dag = ContinuousLinearMap.id ℝ Z := by
  rw [ofSharedLatent]

variable (P : PairedAutoencoder Q B Z_q Z_b)

/-- Latent model code $\mathbf{z}_q = E_q(\mathbf{q})$. -/
def encodeModel (q : Q) : Z_q := P.E_q q

theorem encodeModel_def (q : Q) : P.encodeModel q = P.E_q q := by
  rw [encodeModel]

@[simp, grind =] theorem encodeModel_apply (q : Q) : P.encodeModel q = P.E_q q := by
  rw [encodeModel]

/-- Latent data code $\mathbf{z}_b = E_b(\mathbf{b})$. -/
def encodeData (b : B) : Z_b := P.E_b b

theorem encodeData_def (b : B) : P.encodeData b = P.E_b b := by
  rw [encodeData]

@[simp, grind =] theorem encodeData_apply (b : B) : P.encodeData b = P.E_b b := by
  rw [encodeData]

/-- Autoencoded model representation $\widetilde{\mathbf{q}} = D_q(E_q(\mathbf{q}))$. -/
def autoencodeModel (q : Q) : Q := P.D_q (P.E_q q)

theorem autoencodeModel_def (q : Q) : P.autoencodeModel q = P.D_q (P.E_q q) := by
  rw [autoencodeModel]

@[simp, grind =] theorem autoencodeModel_apply (q : Q) : P.autoencodeModel q = P.D_q (P.E_q q) := by
  rw [autoencodeModel]

/-- Autoencoded data representation $\widetilde{\mathbf{b}} = D_b(E_b(\mathbf{b}))$. -/
def autoencodeData (b : B) : B := P.D_b (P.E_b b)

theorem autoencodeData_def (b : B) : P.autoencodeData b = P.D_b (P.E_b b) := by
  rw [autoencodeData]

@[simp, grind =] theorem autoencodeData_apply (b : B) : P.autoencodeData b = P.D_b (P.E_b b) := by
  rw [autoencodeData]

/-- Latent forward image $\mathbf{M} E_q(\mathbf{q}) \in \mathcal{Z}_b$. -/
def latentForward (q : Q) : Z_b := P.M (P.E_q q)

theorem latentForward_def (q : Q) : P.latentForward q = P.M (P.E_q q) := by
  rw [latentForward]

@[simp, grind =] theorem latentForward_apply (q : Q) : P.latentForward q = P.M (P.E_q q) := by
  rw [latentForward]

/-- Latent inverse estimate $\mathbf{z}^\star = \widehat{\mathbf{z}} =
\mathbf{M}^\dagger E_b(\mathbf{b}) \in \mathcal{Z}_q$. -/
def latentInverse (b : B) : Z_q := P.M_dag (P.E_b b)

theorem latentInverse_def (b : B) : P.latentInverse b = P.M_dag (P.E_b b) := by
  rw [latentInverse]

@[simp, grind =] theorem latentInverse_apply (b : B) : P.latentInverse b = P.M_dag (P.E_b b) := by
  rw [latentInverse]

/-- Likelihood-free surrogate forward mapping
$\bar{\mathbf{b}} = D_b(\mathbf{M} E_q(\mathbf{q}))$. -/
def surrogateForward (q : Q) : B := P.D_b (P.M (P.E_q q))

theorem surrogateForward_def (q : Q) : P.surrogateForward q = P.D_b (P.M (P.E_q q)) := by
  rw [surrogateForward]

@[simp, grind =] theorem surrogateForward_apply (q : Q) :
    P.surrogateForward q = P.D_b (P.M (P.E_q q)) := by
  rw [surrogateForward]

theorem surrogateForward_eq_D_b_latentForward (q : Q) :
    P.surrogateForward q = P.D_b (P.latentForward q) := by
  rw [surrogateForward_apply, latentForward_apply]

/-- Likelihood-free surrogate inverse estimator
$\widehat{\mathbf{q}} = D_q(\mathbf{M}^\dagger E_b(\mathbf{b}))$. -/
def surrogateInverse (b : B) : Q := P.D_q (P.M_dag (P.E_b b))

theorem surrogateInverse_def (b : B) : P.surrogateInverse b = P.D_q (P.M_dag (P.E_b b)) := by
  rw [surrogateInverse]

@[simp, grind =] theorem surrogateInverse_apply (b : B) :
    P.surrogateInverse b = P.D_q (P.M_dag (P.E_b b)) := by
  rw [surrogateInverse]

theorem surrogateInverse_eq_D_q_latentInverse (b : B) :
    P.surrogateInverse b = P.D_q (P.latentInverse b) := by
  rw [surrogateInverse_apply, latentInverse_apply]

/-- Reconstructed observation $\widehat{\mathbf{b}} = D_b(\mathbf{M} E_q(\widehat{\mathbf{q}}))$. -/
def reconstructedObs (b : B) : B := P.D_b (P.M (P.E_q (P.surrogateInverse b)))

theorem reconstructedObs_def (b : B) :
    P.reconstructedObs b = P.D_b (P.M (P.E_q (P.surrogateInverse b))) := by
  rw [reconstructedObs]

@[simp, grind =] theorem reconstructedObs_apply (b : B) :
    P.reconstructedObs b = P.D_b (P.M (P.E_q (P.surrogateInverse b))) := by
  rw [reconstructedObs]

theorem reconstructedObs_eq_surrogateForward_surrogateInverse (b : B) :
    P.reconstructedObs b = P.surrogateForward (P.surrogateInverse b) := by
  rw [reconstructedObs_apply, surrogateForward_apply]

theorem ofSharedLatent_latentForward (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) (q : Q) : (ofSharedLatent E_q D_q E_b D_b).latentForward q = E_q q := by
  rw [latentForward_apply, ofSharedLatent_M, ContinuousLinearMap.id_apply, ofSharedLatent_E_q]

theorem ofSharedLatent_latentInverse (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) (b : B) : (ofSharedLatent E_q D_q E_b D_b).latentInverse b = E_b b := by
  rw [latentInverse_apply, ofSharedLatent_M_dag, ContinuousLinearMap.id_apply, ofSharedLatent_E_b]

theorem ofSharedLatent_surrogateForward (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) (q : Q) :
    (ofSharedLatent E_q D_q E_b D_b).surrogateForward q = D_b (E_q q) := by
  rw [surrogateForward_eq_D_b_latentForward, ofSharedLatent_latentForward, ofSharedLatent_D_b]

theorem ofSharedLatent_surrogateInverse (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) (b : B) :
    (ofSharedLatent E_q D_q E_b D_b).surrogateInverse b = D_q (E_b b) := by
  rw [surrogateInverse_eq_D_q_latentInverse, ofSharedLatent_latentInverse, ofSharedLatent_D_q]

theorem ofSharedLatent_reconstructedObs (E_q : Q → Z) (D_q : Z → Q) (E_b : B → Z)
    (D_b : Z → B) (b : B) :
    (ofSharedLatent E_q D_q E_b D_b).reconstructedObs b = D_b (E_q (D_q (E_b b))) := by
  rw [reconstructedObs_eq_surrogateForward_surrogateInverse, ofSharedLatent_surrogateInverse,
    ofSharedLatent_surrogateForward]

/-- Exact diagram-commutation identity for Figure 1: if the upper square
commutes ($\mathbf{M} E_q(\mathbf{q}) = E_b(F(\mathbf{q}))$) and the data autoencoder is exact
at $F(\mathbf{q})$, then the surrogate forward map equals $F(\mathbf{q})$. -/
theorem surrogateForward_eq_of_exact_diagram (F : Q → B) {q : Q}
    (hsquare : P.M (P.E_q q) = P.E_b (F q)) (hae : P.autoencodeData (F q) = F q) :
    P.surrogateForward q = F q := by
  rw [surrogateForward_apply, hsquare, ← autoencodeData_apply, hae]

/-- Exact diagram-commutation identity for Figure 1: if the lower square
commutes ($\mathbf{M}^\dagger E_b(\mathbf{b}) = E_q(F^\dagger(\mathbf{b}))$) and the model
autoencoder is exact at $F^\dagger(\mathbf{b})$, then the surrogate inverse equals
$F^\dagger(\mathbf{b})$. -/
theorem surrogateInverse_eq_of_exact_diagram (F_dag : B → Q) {b : B}
    (hsquare : P.M_dag (P.E_b b) = P.E_q (F_dag b)) (hae : P.autoencodeModel (F_dag b) = F_dag b) :
    P.surrogateInverse b = F_dag b := by
  rw [surrogateInverse_apply, hsquare, ← autoencodeModel_apply, hae]

end Architecture

section ReducedOrderBridge

/-- Extract the model-space `ReducedOrder.Autoencoder nQ nZq` from a paired autoencoder on
Euclidean model and latent spaces. -/
def toModelAutoencoder {nQ nZq nZb : ℕ} {B : Type*}
    (P : PairedAutoencoder (EuclideanSpace ℝ (Fin nQ)) B (EuclideanSpace ℝ (Fin nZq))
      (EuclideanSpace ℝ (Fin nZb))) : ReducedOrder.Autoencoder nQ nZq where
  encode q := (P.E_q (WithLp.toLp 2 q)).ofLp
  decode z := (P.D_q (WithLp.toLp 2 z)).ofLp

/-- Extract the data-space `ReducedOrder.Autoencoder nB nZb` from a paired autoencoder on
Euclidean data and latent spaces. -/
def toDataAutoencoder {nB nZq nZb : ℕ} {Q : Type*}
    (P : PairedAutoencoder Q (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nZq))
      (EuclideanSpace ℝ (Fin nZb))) : ReducedOrder.Autoencoder nB nZb where
  encode b := (P.E_b (WithLp.toLp 2 b)).ofLp
  decode z := (P.D_b (WithLp.toLp 2 z)).ofLp

theorem toLp_toModelAutoencoder_reconstruct {nQ nZq nZb : ℕ} {B : Type*}
    (P : PairedAutoencoder (EuclideanSpace ℝ (Fin nQ)) B (EuclideanSpace ℝ (Fin nZq))
      (EuclideanSpace ℝ (Fin nZb))) (q : EuclideanSpace ℝ (Fin nQ)) :
    WithLp.toLp 2 (P.toModelAutoencoder.reconstruct q.ofLp) = P.autoencodeModel q := by
  rw [ReducedOrder.Autoencoder.reconstruct_def, toModelAutoencoder, autoencodeModel_apply]

theorem toLp_toDataAutoencoder_reconstruct {nB nZq nZb : ℕ} {Q : Type*}
    (P : PairedAutoencoder Q (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nZq))
      (EuclideanSpace ℝ (Fin nZb))) (b : EuclideanSpace ℝ (Fin nB)) :
    WithLp.toLp 2 (P.toDataAutoencoder.reconstruct b.ofLp) = P.autoencodeData b := by
  rw [ReducedOrder.Autoencoder.reconstruct_def, toDataAutoencoder, autoencodeData_apply]

/-- Build a Euclidean `PairedAutoencoder` from two canonical `ReducedOrder.Autoencoder` components
and linear latent bridge operators $\mathbf{M}, \mathbf{M}^\dagger$. -/
def ofReducedOrderAutoencoders {nQ nB nZq nZb : ℕ}
    (ae_q : ReducedOrder.Autoencoder nQ nZq) (ae_b : ReducedOrder.Autoencoder nB nZb)
    (M : EuclideanSpace ℝ (Fin nZq) →L[ℝ] EuclideanSpace ℝ (Fin nZb))
    (M_dag : EuclideanSpace ℝ (Fin nZb) →L[ℝ] EuclideanSpace ℝ (Fin nZq)) :
    PairedAutoencoder (EuclideanSpace ℝ (Fin nQ)) (EuclideanSpace ℝ (Fin nB))
      (EuclideanSpace ℝ (Fin nZq)) (EuclideanSpace ℝ (Fin nZb)) where
  E_q q := WithLp.toLp 2 (ae_q.encode q.ofLp)
  D_q z := WithLp.toLp 2 (ae_q.decode z.ofLp)
  E_b b := WithLp.toLp 2 (ae_b.encode b.ofLp)
  D_b z := WithLp.toLp 2 (ae_b.decode z.ofLp)
  M := M
  M_dag := M_dag

theorem ofReducedOrderAutoencoders_autoencodeModel {nQ nB nZq nZb : ℕ}
    (ae_q : ReducedOrder.Autoencoder nQ nZq) (ae_b : ReducedOrder.Autoencoder nB nZb)
    (M : EuclideanSpace ℝ (Fin nZq) →L[ℝ] EuclideanSpace ℝ (Fin nZb))
    (M_dag : EuclideanSpace ℝ (Fin nZb) →L[ℝ] EuclideanSpace ℝ (Fin nZq))
    (q : EuclideanSpace ℝ (Fin nQ)) :
    (ofReducedOrderAutoencoders ae_q ae_b M M_dag).autoencodeModel q =
      WithLp.toLp 2 (ae_q.reconstruct q.ofLp) := by
  rw [autoencodeModel_apply, ofReducedOrderAutoencoders, ReducedOrder.Autoencoder.reconstruct_def]

theorem ofReducedOrderAutoencoders_autoencodeData {nQ nB nZq nZb : ℕ}
    (ae_q : ReducedOrder.Autoencoder nQ nZq) (ae_b : ReducedOrder.Autoencoder nB nZb)
    (M : EuclideanSpace ℝ (Fin nZq) →L[ℝ] EuclideanSpace ℝ (Fin nZb))
    (M_dag : EuclideanSpace ℝ (Fin nZb) →L[ℝ] EuclideanSpace ℝ (Fin nZq))
    (b : EuclideanSpace ℝ (Fin nB)) :
    (ofReducedOrderAutoencoders ae_q ae_b M M_dag).autoencodeData b =
      WithLp.toLp 2 (ae_b.reconstruct b.ofLp) := by
  rw [autoencodeData_apply, ofReducedOrderAutoencoders, ReducedOrder.Autoencoder.reconstruct_def]

end ReducedOrderBridge

end PairedAutoencoder

end Papers.arxiv_2405_13220
