module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.RegressionDecomposition

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Section 4 Fixed-Regressor Counterexample under Exchangeable Gaussian Errors

Formalizes the Section 4 counterexample (`ArxivVersionFinal.tex`,
line 1076): for $y = \beta 1_n + \varepsilon$ with fixed design $X_n = [1_n]$ and
$\varepsilon_n \sim \mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$),
$\widehat{\beta}_n - \beta \sim \mathcal{N}(0, \rho + (1 - \rho)/n)$, while
$\mathbb{E}[L_{n,1}^2] = (1 - \rho)/n$ and $L_{n,1} \to 0$ in probability, so
$T_{n,1} \not\rightsquigarrow \mathcal{N}(0, 1)$.

## Main declarations

- `fixedOneDesign`, `fixedOneDesign_def`, `gramMatrix_fixedOneDesign`,
  `isUnit_gramMatrix_fixedOneDesign`, `inv_gramMatrix_fixedOneDesign`,
  `multipleOlsEstimate_fixedOneDesign`, `multipleOlsEstimate_fixedOneDesign_add`,
  `olsSigmaHatSq_fixedOneDesign_add`, `olsStdErr_fixedOneDesign_sq`: algebraic identities for
  $X_n = [1_n]$.
- `hasLaw_olsEstimate_sub_fixedOneDesign`, `integrable_sq_olsStdErr_fixedOneDesign`,
  `integral_sq_olsStdErr_fixedOneDesign`, `tendsto_olsStdErr_fixedOneDesign_in_prob`,
  `ae_olsStdErr_fixedOneDesign_ne_zero`, `not_tendstoInDistribution_olsTStat_fixedOneDesign`:
  finite-sample laws, second moment collapse, and failure of asymptotic normality for $T_{n,1}$.
- `exists_fixedRegressorCounterexample_witness`: constructive `[Nontrivial]` witness on
  $\Omega_n = \mathbb{R}^n$ with $P_n = \mathcal{N}(0, V_{1,\rho})$.

## Source correspondence & errata

`ArxivVersionFinal.tex` (`arXiv:2410.05567v1`), Section 4
(`\label{discussion}`, line 1076). Errata: none in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

/-! ### 1. Fixed Intercept Design Matrix and Deterministic OLS Identities -/

section FixedDesignAlgebra

/-- The fixed intercept design matrix $X_n = [1_n] \in \mathbb{R}^{n \times 1}$. -/
def fixedOneDesign (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

lemma fixedOneDesign_def (n : ℕ) : fixedOneDesign n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
lemma fixedOneDesign_apply (n : ℕ) (i : Fin n) (j : Fin 1) : fixedOneDesign n i j = 1 := rfl

@[simp, grind =]
lemma fixedOneDesign_mulVec (n : ℕ) (b : Fin 1 → ℝ) :
    fixedOneDesign n *ᵥ b = fun _ ↦ b 0 := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- The Gram matrix of the fixed intercept design is $X_n^\top X_n = n I_1$. -/
theorem gramMatrix_fixedOneDesign (n : ℕ) :
    ProbabilityTheory.gramMatrix (fixedOneDesign n) =
      (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext j k; rw [Fin.eq_zero j, Fin.eq_zero k, ProbabilityTheory.gramMatrix_apply]; simp

/-- For $n \ge 1$, the Gram matrix $X_n^\top X_n$ of `fixedOneDesign n` is invertible. -/
theorem isUnit_gramMatrix_fixedOneDesign {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (ProbabilityTheory.gramMatrix (fixedOneDesign n)) := by
  rw [gramMatrix_fixedOneDesign, Matrix.isUnit_iff_isUnit_det]
  simp [show (n : ℝ) ≠ 0 by positivity]

/-- For $n \ge 1$, `(gramMatrix (fixedOneDesign n))⁻¹ = n⁻¹ • 1`. -/
theorem inv_gramMatrix_fixedOneDesign {n : ℕ} (hn : 1 ≤ n) :
    (ProbabilityTheory.gramMatrix (fixedOneDesign n))⁻¹ =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [gramMatrix_fixedOneDesign]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

@[simp, grind =]
lemma inv_gramMatrix_fixedOneDesign_zero_zero {n : ℕ} (hn : 1 ≤ n) :
    (ProbabilityTheory.gramMatrix (fixedOneDesign n))⁻¹ 0 0 = (n : ℝ)⁻¹ := by
  simp [inv_gramMatrix_fixedOneDesign hn]

/-- For $n \ge 1$, $\widehat{\beta}(X_n, y)_0 = n^{-1} \sum_{i=1}^n y_i$. -/
theorem multipleOlsEstimate_fixedOneDesign {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n) y 0 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, y i := by
  rw [ProbabilityTheory.multipleOlsEstimate_def, inv_gramMatrix_fixedOneDesign hn]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- For $n \ge 1$,
$\widehat{\beta}(X_n, X_n b + \varepsilon)_0 = b_0 + n^{-1} \sum_i \varepsilon_i$. -/
theorem multipleOlsEstimate_fixedOneDesign_add {n : ℕ} (hn : 1 ≤ n) (b : Fin 1 → ℝ)
    (ε : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n) (fixedOneDesign n *ᵥ b + ε) 0 =
      b 0 + (n : ℝ)⁻¹ * ∑ i : Fin n, ε i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_fixedOneDesign hn)
  rw [ProbabilityTheory.multipleOlsEstimate_mulVec_add hdet b ε, Pi.add_apply,
    multipleOlsEstimate_fixedOneDesign hn ε]

/-- For $n \ge 1$,
$\widehat{\sigma}^2 = \frac{1}{n - 1} \sum_{i=1}^n (\varepsilon_i - \bar{\varepsilon})^2$. -/
theorem olsSigmaHatSq_fixedOneDesign_add {n : ℕ} (hn : 1 ≤ n) (b : Fin 1 → ℝ) (ε : Fin n → ℝ) :
    olsSigmaHatSq (fixedOneDesign n) (fixedOneDesign n *ᵥ b + ε) =
      (∑ i : Fin n, (ε i - (n : ℝ)⁻¹ * ∑ k : Fin n, ε k) ^ 2) / ((n : ℝ) - 1) := by
  rw [olsSigmaHatSq_mulVec_add (isUnit_gramMatrix_fixedOneDesign hn) b ε, olsSigmaHatSq_def,
    ProbabilityTheory.olsObjective_def]
  have hfit : ∀ i : Fin n,
      (fixedOneDesign n *ᵥ ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n) ε) i =
        (n : ℝ)⁻¹ * ∑ k : Fin n, ε k := fun _ ↦ by
    rw [fixedOneDesign_mulVec, multipleOlsEstimate_fixedOneDesign hn ε]
  simp only [hfit, Nat.cast_one]

/-- For $n \ge 2$, the squared OLS standard error under $y = X_n b + \varepsilon$ satisfies
$L_0^2 = \frac{1}{n(n - 1)} \sum_{i=1}^n (\varepsilon_i - \bar{\varepsilon})^2$. -/
theorem olsStdErr_fixedOneDesign_sq {n : ℕ} (hn : 2 ≤ n) (b : Fin 1 → ℝ) (ε : Fin n → ℝ) :
    olsStdErr (fixedOneDesign n) (fixedOneDesign n *ᵥ b + ε) 0 ^ 2 =
      (∑ i : Fin n, (ε i - (n : ℝ)⁻¹ * ∑ k : Fin n, ε k) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [olsStdErr_def, olsSigmaHatSq_fixedOneDesign_add hn1 b ε,
    inv_gramMatrix_fixedOneDesign_zero_zero hn1,
    Real.sq_sqrt (mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by linarith)) (inv_nonneg.mpr (by positivity)))]
  set S := ∑ i : Fin n, (ε i - (n : ℝ)⁻¹ * ∑ k : Fin n, ε k) ^ 2
  field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) - 1 ≠ 0 by linarith]

private lemma sum_sq_sub_mean_eq {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ k : Fin n, x k) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, x k) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set m : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, x k
  have hsum_x : ∑ i : Fin n, x i = (n : ℝ) * m := by simp only [m]; field_simp [hn_ne]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_x]
  ring

private lemma sq_olsStdErr_fixedOneDesign_eq {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (ε : Fin n → ℝ) :
    olsStdErr (fixedOneDesign n) (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε) 0 ^ 2 =
      ((∑ i : Fin n, ε i ^ 2) - (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, ε k) ^ 2) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [olsStdErr_fixedOneDesign_sq hn (fun _ ↦ β) ε, sum_sq_sub_mean_eq (by omega) ε]

end FixedDesignAlgebra

/-! ### 2. Exact Finite-Sample Law, Standard-Error Collapse, and Non-Normality of $T_{n,1}$ -/

section FixedRegressorCounterexample

private lemma inner_toLp_eq_dotProduct {n : ℕ} (x y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = y ⬝ᵥ x := by
  simp [PiLp.inner_apply, dotProduct]

private lemma integrable_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    Integrable (fun ω ↦ X ω ^ 2) μ :=
  ((memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
    (hX.map_eq.symm ▸ memLp_id_gaussianReal 2)).integrable_sq

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    ∫ ω, X ω ^ 2 ∂μ = (v : ℝ) := by
  have hmap : ∫ ω, X ω ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
  have hv := ProbabilityTheory.variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  simp only [Pi.pow_apply, id_eq, variance_id_gaussianReal, integral_id_gaussianReal,
    zero_pow two_ne_zero, sub_zero] at hv
  exact hmap.trans hv.symm

private lemma hasLaw_coord_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Ω → Fin n → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : HasLaw (fun ω ↦ WithLp.toLp 2 (ε ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) P) (i : Fin n) :
    HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 1) P := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (basisVec n i)
  have hproj := hasLaw_inner_right_multivariateGaussian
    (exchangeableCorrMatrix_posDef hρ0 hρ1).posSemidef hε u
  have hfun : (fun ω ↦ ⟪WithLp.toLp 2 (ε ω), u⟫) = fun ω ↦ ε ω i := by
    ext ω; rw [inner_toLp_eq_dotProduct, dotProduct_basisVec_left]
  have hvar : (⟨u.ofLp ⬝ᵥ (exchangeableCorrMatrix n ρ).mulVec u.ofLp,
      (exchangeableCorrMatrix_posDef hρ0 hρ1).posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
      1 := NNReal.coe_injective <| by
    change basisVec n i ⬝ᵥ (exchangeableCorrMatrix n ρ *ᵥ basisVec n i) = 1
    rw [basisVec_dotProduct_matrix_mulVec_basisVec]
    simp [exchangeableCorrMatrix_def]
  rwa [hfun, inner_zero_left, hvar] at hproj

private lemma hasLaw_mean_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : Ω → Fin n → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : HasLaw (fun ω ↦ WithLp.toLp 2 (ε ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) P) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ε ω i)
      (gaussianReal 0 ⟨ρ + (1 - ρ) / (n : ℝ),
        add_nonneg hρ0 (div_nonneg (sub_nonneg.mpr hρ1.le) (Nat.cast_nonneg n))⟩) P := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((n : ℝ)⁻¹ • oneVec n)
  have hproj := hasLaw_inner_right_multivariateGaussian
    (exchangeableCorrMatrix_posDef hρ0 hρ1).posSemidef hε u
  have hfun : (fun ω ↦ ⟪WithLp.toLp 2 (ε ω), u⟫) = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ε ω i := by
    ext ω; rw [inner_toLp_eq_dotProduct]; simp [dotProduct, Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hvar : (⟨u.ofLp ⬝ᵥ (exchangeableCorrMatrix n ρ).mulVec u.ofLp,
      (exchangeableCorrMatrix_posDef hρ0 hρ1).posSemidef.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
      ⟨ρ + (1 - ρ) / (n : ℝ),
        add_nonneg hρ0 (div_nonneg (sub_nonneg.mpr hρ1.le) (Nat.cast_nonneg n))⟩ :=
      NNReal.coe_injective <| by
    change u.ofLp ⬝ᵥ (exchangeableCorrMatrix n ρ *ᵥ u.ofLp) = ρ + (1 - ρ) / (n : ℝ)
    rw [exchangeableCorrMatrix_dotProduct_mulVec]
    have hdot : u.ofLp ⬝ᵥ u.ofLp = (n : ℝ)⁻¹ := by
      simp [u, dotProduct, oneVec_apply]; field_simp [hn_ne]
    have hsum : ∑ i : Fin n, u.ofLp i = 1 := by simp [u, oneVec_apply, mul_inv_cancel₀ hn_ne]
    rw [hdot, hsum]; field_simp [hn_ne]; ring
  rwa [hfun, inner_zero_left, hvar] at hproj

section MeasureSeq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {ε : ∀ n, Ω n → Fin n → ℝ} {ρ : ℝ}

/-- For $n \ge 1$ and $\varepsilon_n \sim \mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$), the
centered OLS estimator satisfies
$\widehat{\beta}_n - \beta \sim \mathcal{N}(0, \rho + (1 - \rho)/n)$. -/
theorem hasLaw_olsEstimate_sub_fixedOneDesign (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 - β)
      (gaussianReal 0 ⟨ρ + (1 - ρ) / (n : ℝ),
        add_nonneg hρ0.le (div_nonneg (sub_nonneg.mpr hρ1.le) (Nat.cast_nonneg n))⟩) (P n) := by
  have heq : (fun ω ↦ ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 - β) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ε n ω i := by
    ext ω; rw [multipleOlsEstimate_fixedOneDesign_add hn (fun _ ↦ β) (ε n ω)]; ring
  rw [heq]; exact hasLaw_mean_eps hn hρ0.le hρ1 (hε n)

/-- For $n \ge 2$ and $\varepsilon_n \sim \mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$), the
squared classical OLS standard error $L_{n,1}^2$ is integrable under `P n`. -/
theorem integrable_sq_olsStdErr_fixedOneDesign (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun ω ↦ olsStdErr (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 ^ 2) (P n) := by
  simp_rw [sq_olsStdErr_fixedOneDesign_eq hn β]
  exact ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_sq_of_hasLaw_gaussianReal (hasLaw_coord_eps hρ0.le hρ1 (hε n) i)).sub
    ((integrable_sq_of_hasLaw_gaussianReal
      (hasLaw_mean_eps (by omega) hρ0.le hρ1 (hε n))).const_mul (n : ℝ))).div_const _

/-- For $n \ge 2$ and $\varepsilon_n \sim \mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$), the
second moment of the classical OLS standard error equals $\mathbb{E}[L_{n,1}^2] = (1 - \rho)/n$. -/
theorem integral_sq_olsStdErr_fixedOneDesign (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, olsStdErr (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 ^ 2 ∂(P n) = (1 - ρ) / (n : ℝ) := by
  simp_rw [sq_olsStdErr_fixedOneDesign_eq hn β]
  have hint_eps : ∀ i : Fin n, Integrable (fun ω ↦ ε n ω i ^ 2) (P n) := fun i ↦
    integrable_sq_of_hasLaw_gaussianReal (hasLaw_coord_eps hρ0.le hρ1 (hε n) i)
  have hint_bar : Integrable (fun ω ↦ ((n : ℝ)⁻¹ * ∑ k : Fin n, ε n ω k) ^ 2) (P n) :=
    integrable_sq_of_hasLaw_gaussianReal (hasLaw_mean_eps (by omega) hρ0.le hρ1 (hε n))
  have hval_bar : ∫ ω, ((n : ℝ)⁻¹ * ∑ k : Fin n, ε n ω k) ^ 2 ∂(P n) = ρ + (1 - ρ) / (n : ℝ) :=
    integral_sq_of_hasLaw_gaussianReal (hasLaw_mean_eps (by omega) hρ0.le hρ1 (hε n))
  rw [integral_div, integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_eps i)
      (hint_bar.const_mul (n : ℝ)),
    integral_finsetSum Finset.univ fun i _ ↦ hint_eps i, integral_const_mul]
  simp_rw [fun i ↦ integral_sq_of_hasLaw_gaussianReal (hasLaw_coord_eps hρ0.le hρ1 (hε n) i),
    hval_bar, NNReal.coe_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp [show (n : ℝ) ≠ 0 by positivity, show (n : ℝ) - 1 ≠ 0 by linarith]; ring

/-- The classical OLS standard error $L_{n,1}$ converges to $0$ in probability as $n \to \infty$
under exchangeable Gaussian errors $\mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$). -/
theorem tendsto_olsStdErr_fixedOneDesign_in_prob
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (P n).real {ω | δ ≤ olsStdErr (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ ((1 - ρ) / δ ^ 2) / (n : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hset : {ω | δ ≤ olsStdErr (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0} =
      {ω | δ ^ 2 ≤ olsStdErr (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 ^ 2} := by
    ext ω; exact (sq_le_sq₀ hδ.le (olsStdErr_nonneg _ _ _)).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P n) (ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_olsStdErr_fixedOneDesign hρ0 hρ1 hε β hn) (δ ^ 2)
  rw [integral_sq_olsStdErr_fixedOneDesign hρ0 hρ1 hε β hn] at hmarkov
  rw [hset]
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hle := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hδ2_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hδ2_pos.ne', one_mul] at hle
  exact hle.trans_eq (by ring)

/-- For $n \ge 2$ and $\rho < 1$, the classical OLS standard error is almost surely nonzero:
$P_n(L_{n,1} = 0) = 0$. -/
theorem ae_olsStdErr_fixedOneDesign_ne_zero
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    P n {ω | olsStdErr (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 = 0} = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (basisVec n i0 - basisVec n i1)
  have hproj := hasLaw_inner_right_multivariateGaussian
    (exchangeableCorrMatrix_posDef hρ0.le hρ1).posSemidef (hε n) u
  have hfun : (fun ω ↦ ⟪WithLp.toLp 2 (ε n ω), u⟫) = fun ω ↦ ε n ω i0 - ε n ω i1 := by
    ext ω; rw [inner_toLp_eq_dotProduct]; simp [sub_dotProduct, dotProduct_basisVec_left]
  let v : ℝ≥0 := ⟨2 * (1 - ρ), mul_nonneg (by norm_num) (sub_nonneg.mpr hρ1.le)⟩
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero]; change 2 * (1 - ρ) ≠ 0; linarith
  have hvar_nn :
      (⟨u.ofLp ⬝ᵥ (exchangeableCorrMatrix n ρ).mulVec u.ofLp,
        (exchangeableCorrMatrix_posDef hρ0.le hρ1).posSemidef.dotProduct_mulVec_nonneg
          u.ofLp⟩ : ℝ≥0) = v := NNReal.coe_injective <| by
    change (basisVec n i0 - basisVec n i1) ⬝ᵥ
      (exchangeableCorrMatrix n ρ *ᵥ (basisVec n i0 - basisVec n i1)) = 2 * (1 - ρ)
    rw [exchangeableCorrMatrix_dotProduct_mulVec]
    have hdot_u : (basisVec n i0 - basisVec n i1) ⬝ᵥ (basisVec n i0 - basisVec n i1) = 2 := by
      simp [sub_dotProduct, dotProduct_sub, dotProduct_basisVec_left, basisVec_apply, h01,
        h01.symm]; norm_num
    have hsum_u : ∑ k : Fin n, (basisVec n i0 - basisVec n i1) k = 0 := by
      simp [Finset.sum_sub_distrib, basisVec_apply]
    rw [hdot_u, hsum_u]; ring
  rw [hfun, inner_zero_left, hvar_nn] at hproj
  have hnull_diff : P n {ω | ε n ω i0 - ε n ω i1 = 0} = 0 := by
    rw [show {ω | ε n ω i0 - ε n ω i1 = 0} = (fun ω ↦ ε n ω i0 - ε n ω i1) ⁻¹' {0} from rfl,
      ← Measure.map_apply_of_aemeasurable hproj.aemeasurable (measurableSet_singleton 0),
      hproj.map_eq]
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
    exact measure_singleton 0
  refine measure_mono_null (fun ω hω ↦ ?_) hnull_diff
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsq0 : olsStdErr (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 ^ 2 = 0 := by rw [hω, zero_pow two_ne_zero]
  rw [olsStdErr_fixedOneDesign_sq hn (fun _ ↦ β) (ε n ω)] at hsq0
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp <|
    (div_eq_zero_iff.mp hsq0).resolve_right (mul_ne_zero (by linarith) (by linarith))
  linarith [sq_eq_zero_iff.mp (hterm0 i0 (Finset.mem_univ i0)),
    sq_eq_zero_iff.mp (hterm0 i1 (Finset.mem_univ i1))]

end MeasureSeq

private lemma real_measure_abs_le_lt_quarter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} {v ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ v)
    (hD : HasLaw D (gaussianReal 0 ⟨v, hρ0.le.trans hρ_le⟩) P) :
    P.real {ω | |D ω| ≤ √ρ / (20 * ((√(2 * π))⁻¹ + 1))} < 1 / 4 := by
  have hv_pos : 0 < v := hρ0.trans_le hρ_le
  have hsqrt_v_pos : 0 < √v := Real.sqrt_pos.mpr hv_pos
  have hsqrt_ρ_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ0
  have hK_pos : 0 < (√(2 * π))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  let a : ℝ := 1 / (20 * ((√(2 * π))⁻¹ + 1))
  have ha_pos : 0 < a := by positivity
  let Z : Ω → ℝ := fun ω ↦ D ω / √v
  have hZ_law : HasLaw Z (gaussianReal 0 1) P := by
    have hdiv := gaussianReal_div_const hD (√v)
    have hvar : (⟨v, hρ0.le.trans hρ_le⟩ / NNReal.mk (√v ^ 2) (sq_nonneg (√v)) : ℝ≥0) = 1 :=
      NNReal.coe_injective <| by
        change v / (√v ^ 2) = 1; rw [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
    rwa [zero_div, hvar] at hdiv
  have hsub : {ω | |D ω| ≤ √ρ / (20 * ((√(2 * π))⁻¹ + 1))} ⊆ Z ⁻¹' Ioc (-2 * a) a := by
    intro ω hω
    have hω' : |D ω| ≤ √ρ * a := by simpa only [Set.mem_ofPred_eq, a, mul_one_div] using hω
    have hZ_abs : |Z ω| ≤ a := calc
      |D ω / √v| = |D ω| / √v := by rw [abs_div, abs_of_pos hsqrt_v_pos]
      _ ≤ (√ρ * a) / √v := div_le_div_of_nonneg_right hω' hsqrt_v_pos.le
      _ ≤ (√ρ * a) / √ρ :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_ρ_pos (Real.sqrt_le_sqrt hρ_le)
      _ = a := by field_simp [hsqrt_ρ_pos.ne']
    exact ⟨by linarith [(abs_le.mp hZ_abs).1], (abs_le.mp hZ_abs).2⟩
  have hmeas : P.real {ω | |D ω| ≤ √ρ / (20 * ((√(2 * π))⁻¹ + 1))} ≤
      cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-2 * a) := by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith)]
    refine (measureReal_mono hsub).trans ?_
    rw [← hZ_law.map_eq,
      map_measureReal_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioc]
  have hlip := abs_cdf_gaussianReal_sub_le 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) a (-2 * a)
  have hfrac : (√(2 * π))⁻¹ / ((√(2 * π))⁻¹ + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_one _)
  calc
    P.real {ω | |D ω| ≤ √ρ / (20 * ((√(2 * π))⁻¹ + 1))}
        ≤ cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-2 * a) := hmeas
    _ ≤ |cdf (gaussianReal 0 1) a - cdf (gaussianReal 0 1) (-2 * a)| := le_abs_self _
    _ ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * |a - (-2 * a)| := hlip
    _ = (3 / 20) * ((√(2 * π))⁻¹ / ((√(2 * π))⁻¹ + 1)) := by
          rw [NNReal.coe_one, mul_one, show a - (-2 * a) = 3 * a by ring,
            abs_of_pos (mul_pos (by norm_num) ha_pos)]
          dsimp [a]; field_simp
    _ < 1 / 4 := by nlinarith

/-- The classical OLS $t$-statistic $T_{n,1}$ under the fixed intercept design $X_n = [1_n]$ and
exchangeable Gaussian errors $\mathcal{N}(0, V_{1,\rho})$ ($0 < \rho < 1$) does **not** converge
in distribution to $\mathcal{N}(0, 1)$. -/
theorem not_tendstoInDistribution_olsTStat_fixedOneDesign
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n))
    (β : ℝ) :
    ¬ TendstoInDistribution
      (fun n ω ↦ olsTStat (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) (fun _ ↦ β) 0)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  intro hT
  let D : ∀ n, Ω n → ℝ := fun n ω ↦
    ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n)
      (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 - β
  let L : ∀ n, Ω n → ℝ := fun n ω ↦
    olsStdErr (fixedOneDesign n) (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0
  let T : ∀ n, Ω n → ℝ := fun n ω ↦
    olsTStat (fixedOneDesign n) (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) (fun _ ↦ β) 0
  let c : ℝ := √ρ / (20 * ((√(2 * π))⁻¹ + 1))
  have hc_pos : 0 < c := by positivity [Real.pi_pos]
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds (by norm_num : (1 - 1 / 16 : ℝ) < 1)))
  obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  let M : ℝ := max 1 (max M₁ (-M₂))
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hcdf_pos : 1 - cdf (gaussianReal 0 1) M < 1 / 16 := by
    linarith [hM₁ M ((le_max_left M₁ (-M₂)).trans (le_max_right 1 _))]
  have hcdf_neg : cdf (gaussianReal 0 1) (-M) < 1 / 16 :=
    hM₂ (-M) (neg_le.mp ((le_max_right M₁ (-M₂)).trans (le_max_right 1 _)))
  have hc_lim (x : ℝ) :
      Tendsto (fun n ↦ (P n).real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    have hcont : ContinuousAt (cdf ((gaussianReal 0 1).map id)) x := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [Measure.map_id]; exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
    have hc := hT.tendsto_cdf_of_continuousAt hcont
    rw [Measure.map_id] at hc
    exact hc.congr fun n ↦ Measure.cdf_map (P n) (T n) (hT.forall_aemeasurable n) x
  have hc_pos_tail : Tendsto (fun n ↦ 1 - (P n).real {ω | T n ω ≤ M}) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) M)) := tendsto_const_nhds.sub (hc_lim M)
  let δ : ℝ := c / M
  have hδ_pos : 0 < δ := div_pos hc_pos hM_pos
  obtain ⟨N, hN2, hN_neg, hN_pos, hN_L⟩ := ((eventually_ge_atTop 2).and
    (((hc_lim (-M)).eventually (gt_mem_nhds (by linarith : _ < (1 / 8 : ℝ)))).and
      ((hc_pos_tail.eventually (gt_mem_nhds (by linarith : _ < (1 / 8 : ℝ)))).and
        ((tendsto_olsStdErr_fixedOneDesign_in_prob hρ0 hρ1 hε β hδ_pos).eventually
          (gt_mem_nhds (by norm_num : (1 / 4 : ℝ) > 0)))))).exists
  have hN_pos_gt : (P N).real {ω | M < T N ω} < 1 / 8 := by
    have hcomp := measureReal_add_measureReal_compl₀ (s := {ω | T N ω ≤ M})
      ((hT.forall_aemeasurable N).nullMeasurable (measurableSet_Iic (a := M)))
    rw [probReal_univ, show {ω : Ω N | T N ω ≤ M}ᶜ = {ω : Ω N | M < T N ω} by
      ext ω; simp [not_le]] at hcomp
    linarith
  have hN_D : (P N).real {ω | |D N ω| ≤ c} < 1 / 4 :=
    real_measure_abs_le_lt_quarter hρ0
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hρ1.le) (Nat.cast_nonneg N)))
      (hasLaw_olsEstimate_sub_fixedOneDesign hρ0 hρ1 hε β (by omega : 1 ≤ N))
  have hN_L0 : (P N).real {ω | L N ω = 0} = 0 := by
    rw [measureReal_def, ae_olsStdErr_fixedOneDesign_ne_zero hρ0 hρ1 hε β hN2, ENNReal.toReal_zero]
  have huniv : (Set.univ : Set (Ω N)) ⊆
      {ω | |D N ω| ≤ c} ∪ {ω | δ ≤ L N ω} ∪ {ω | L N ω = 0} ∪
        {ω | T N ω ≤ -M} ∪ {ω | M < T N ω} := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hDc : |D N ω| ≤ c; · simp [hDc]
    by_cases hLδ : δ ≤ L N ω; · simp [hLδ]
    by_cases hL0 : L N ω = 0; · simp [hL0]
    have hL_pos : 0 < L N ω := lt_of_le_of_ne (olsStdErr_nonneg _ _ _) (Ne.symm hL0)
    have hDc_gt : c < |D N ω| := lt_of_not_ge hDc
    have hL_lt : L N ω < δ := lt_of_not_ge hLδ
    have hT_abs : M < |T N ω| := by
      have hTeq : T N ω = D N ω / L N ω := by simp only [T, D, L, olsTStat_def]
      rw [hTeq, abs_div, abs_of_pos hL_pos, lt_div_iff₀ hL_pos]
      have hMδ : M * δ = c := by dsimp [δ]; field_simp [hM_pos.ne']
      nlinarith
    rcases lt_abs.mp hT_abs with hgt | hlt
    · simp [hgt]
    · simp [show T N ω ≤ -M by linarith]
  have htot := (probReal_univ (μ := P N)).symm.le.trans (measureReal_mono huniv)
  grw [measureReal_union_le, measureReal_union_le, measureReal_union_le,
    measureReal_union_le] at htot
  linarith

end FixedRegressorCounterexample

/-! ### 3. Concrete Constructive `[Nontrivial]` Counterexample Witness -/

section Witness

/-- Concrete constructive `[Nontrivial]` witness for the fixed-regressor failure benchmark
(`ArxivVersionFinal.tex:L516-533`, Section 1, and `\label{discussion}`, Section 4):
on $\Omega_n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$ with
$P_n = \mathcal{N}(0, V_{1,\rho})$ and $\varepsilon_n(\omega) = \omega$, every hypothesis and
conclusion holds jointly for any $0 < \rho < 1$ and $\beta \in \mathbb{R}$. -/
theorem exists_fixedRegressorCounterexample_witness {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (β : ℝ) :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (ε : ∀ n, Ω n → Fin n → ℝ),
      (∀ n, 1 ≤ n → Nontrivial (Ω n)) ∧
      (∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (ε n ω))
        (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n)) ∧
      (∀ n, 1 ≤ n → HasLaw (fun ω ↦ ProbabilityTheory.multipleOlsEstimate (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 - β)
        (gaussianReal 0 ⟨ρ + (1 - ρ) / (n : ℝ),
          add_nonneg hρ0.le (div_nonneg (sub_nonneg.mpr hρ1.le) (Nat.cast_nonneg n))⟩) (P n)) ∧
      (∀ n, 2 ≤ n → ∫ ω, olsStdErr (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 ^ 2 ∂(P n) = (1 - ρ) / (n : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ olsStdErr (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0}) atTop (𝓝 0)) ∧
      (∀ n, 2 ≤ n → P n {ω | olsStdErr (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) 0 = 0} = 0) ∧
      ¬ TendstoInDistribution (fun n ω ↦ olsTStat (fixedOneDesign n)
        (fixedOneDesign n *ᵥ (fun _ ↦ β) + ε n ω) (fun _ ↦ β) 0)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let Ω : ℕ → Type := fun n ↦ EuclideanSpace ℝ (Fin n)
  let P : ∀ n, Measure (Ω n) := fun n ↦ multivariateGaussian 0 (exchangeableCorrMatrix n ρ)
  let ε : ∀ n, Ω n → Fin n → ℝ := fun _ ω ↦ ω.ofLp
  have hε : ∀ n, HasLaw (fun ω : Ω n ↦ WithLp.toLp 2 (ε n ω))
      (multivariateGaussian 0 (exchangeableCorrMatrix n ρ)) (P n) := fun _ ↦ HasLaw.id
  refine ⟨Ω, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance, ε, ?_, hε,
    fun n hn ↦ hasLaw_olsEstimate_sub_fixedOneDesign hρ0 hρ1 hε β hn,
    fun n hn ↦ integral_sq_olsStdErr_fixedOneDesign hρ0 hρ1 hε β hn,
    fun δ hδ ↦ tendsto_olsStdErr_fixedOneDesign_in_prob hρ0 hρ1 hε β hδ,
    fun n hn ↦ ae_olsStdErr_fixedOneDesign_ne_zero hρ0 hρ1 hε β hn,
    not_tendstoInDistribution_olsTStat_fixedOneDesign hρ0 hρ1 hε β⟩
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (WithLp.equiv 2 (Fin n → ℝ)).symm.injective.nontrivial

end Witness

end Papers.arxiv_2410_05567
