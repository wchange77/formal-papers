module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.GenericChaining.GaussianChaosTail
public import PaperLib.Probability.GenericChaining.MajorizingMeasure
public import Papers.arxiv_2308_08751.EnsembleUpdates
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Probability.GenericChaining.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Koltchinskii–Lounici $L^q$ Sample Covariance Concentration Bound

Proves Koltchinskii and Lounici's dimension-free $L^q$ ($q \ge 1$) operator-norm concentration
bound for uncentered sample covariance matrices of i.i.d. centered multivariate Gaussian vectors
(`thm:CovarianceExpectationBoundLq`), using Talagrand's majorizing measures theorem and the
Krahmer–Mendelson–Rauhut Gaussian chaos $L^q$ bootstrap under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.08751».gaussianSampleCovLqConst`: explicit universal polynomial
  constant $C(q)$ for the $L^q$ sample covariance bound.
- `Papers.«arxiv-2308.08751».eLpNorm_uncenteredSampleCov_sub_le`: `eLpNorm` version of
  `thm:CovarianceExpectationBoundLq` (`\| |\hat\Sigma - \Sigma| \|_q \le C(q) |\Sigma|
  (\sqrt{r_2(\Sigma)/n} \lor r_2(\Sigma)/n)`).
- `Papers.«arxiv-2308.08751».memLp_uncenteredSampleCov_sub`,
  `Papers.«arxiv-2308.08751».integrable_rpow_norm_uncenteredSampleCov_sub`,
  `Papers.«arxiv-2308.08751».integral_rpow_norm_uncenteredSampleCov_sub_le`: `MemLp`,
  $q$-th moment integrability, and Bochner-integral companions.

## Source correspondence

- `main.tex`: Appendix B.2, Theorem
  `\label{thm:CovarianceExpectationBoundLq}` (lines 1481–1492), citing Koltchinskii and
  Lounici (2017, Corollary 2).
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Explicit Universal Constant -/

section Constant

/-- Explicit universal constant $C(q)$ for the Koltchinskii–Lounici $L^q$ Gaussian sample
covariance inequality (`thm:CovarianceExpectationBoundLq`), built from the constants in
`finset_real_gaussianChaos_lp_le` and `gammaFunctional_two_le_integral_sSup_weighted`. -/
noncomputable def gaussianSampleCovLqConst (q : ℝ) : ℝ :=
  21000 * (400000000 ^ 2 + 400000000 + 1) + 64 * 400000001 * Real.sqrt q + 256 * q

/-- Definitional unfolding of `gaussianSampleCovLqConst`. -/
lemma gaussianSampleCovLqConst_def (q : ℝ) :
    gaussianSampleCovLqConst q =
      21000 * (400000000 ^ 2 + 400000000 + 1) + 64 * 400000001 * Real.sqrt q + 256 * q := by
  rfl

/-- Strict positivity of `gaussianSampleCovLqConst q` for `1 ≤ q`. -/
lemma gaussianSampleCovLqConst_pos {q : ℝ} (hq : 1 ≤ q) :
    0 < gaussianSampleCovLqConst q := by
  rw [gaussianSampleCovLqConst_def]
  have hq0 : 0 ≤ q := by linarith
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  positivity

end Constant

/-! ### 2. Reindexing, Product-Measure Coupling, and Second-Moment Helpers -/

section CouplingHelpers

private lemma l2_opNorm_submatrix_equiv {d d' : Type*} [Fintype d] [DecidableEq d]
    [Fintype d'] [DecidableEq d'] (e : d ≃ d') (M : Matrix d d ℝ) :
    ‖M.submatrix e.symm e.symm‖ = ‖M‖ := by
  have hnorm_comp (v : d' → ℝ) :
      ‖WithLp.toLp 2 (fun i : d ↦ v (e i))‖ = ‖WithLp.toLp 2 v‖ := by
    have hsq : ‖WithLp.toLp 2 (fun i : d ↦ v (e i))‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp e (fun j ↦ v j ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : d ↦ v (e i))),
      norm_nonneg (WithLp.toLp 2 v)]
  have hnorm_comp' (w : d → ℝ) :
      ‖WithLp.toLp 2 (fun j : d' ↦ w (e.symm j))‖ = ‖WithLp.toLp 2 w‖ := by
    have hsq : ‖WithLp.toLp 2 (fun j : d' ↦ w (e.symm j))‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp e.symm (fun i ↦ w i ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : d' ↦ w (e.symm j))),
      norm_nonneg (WithLp.toLp 2 w)]
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    let x' : EuclideanSpace ℝ d := WithLp.toLp 2 (fun i ↦ x (e i))
    have hmul : (M.submatrix e.symm e.symm).toEuclideanLin x =
        WithLp.toLp 2 (fun j ↦ (M.toEuclideanLin x') (e.symm j)) := by
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, x']
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (Equiv.sum_comp e.symm fun i ↦ M (e.symm j) i * x.ofLp (e i))
      rw [Equiv.apply_symm_apply]
    change ‖(M.submatrix e.symm e.symm).toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
    rw [hmul, hnorm_comp']
    have hop : ‖M.toEuclideanLin x'‖ ≤ ‖M‖ * ‖x'‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm x'
    exact hop.trans_eq (congrArg (‖M‖ * ·) (hnorm_comp x.ofLp))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let y' : EuclideanSpace ℝ d' := WithLp.toLp 2 (fun j ↦ y (e.symm j))
    have hmul : M.toEuclideanLin y =
        WithLp.toLp 2 (fun i ↦ ((M.submatrix e.symm e.symm).toEuclideanLin y') (e i)) := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, y']
      exact (Equiv.sum_comp e.symm (fun k ↦ M i k * y k)).symm.trans (by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp)
    change ‖M.toEuclideanLin y‖ ≤ ‖M.submatrix e.symm e.symm‖ * ‖y‖
    rw [hmul, hnorm_comp]
    have hop : ‖(M.submatrix e.symm e.symm).toEuclideanLin y'‖ ≤
        ‖M.submatrix e.symm e.symm‖ * ‖y'‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          (M.submatrix e.symm e.symm)).le_opNorm y'
    exact hop.trans_eq (congrArg (‖M.submatrix e.symm e.symm‖ * ·) (hnorm_comp' y.ofLp))

private lemma effectiveDim_submatrix_equiv {d d' : Type*} [Fintype d] [DecidableEq d]
    [Fintype d'] [DecidableEq d'] (e : d ≃ d') (M : Matrix d d ℝ) :
    effectiveDim (M.submatrix e.symm e.symm) = effectiveDim M := by
  rw [effectiveDim_def, effectiveDim_def, l2_opNorm_submatrix_equiv e M]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i ↦ M i i)

private lemma pi_gaussianReal_prod_map_curry (n d₀ : ℕ) :
    (Measure.pi fun _ : Fin n × Fin d₀ ↦ gaussianReal 0 1).map
        (fun (ξ : Fin n × Fin d₀ → ℝ) (i : Fin n) (r : Fin d₀) ↦ ξ (i, r)) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d₀ ↦ gaussianReal 0 1 := by
  let ψ : (Fin n × Fin d₀ → ℝ) → (Fin n → Fin d₀ → ℝ) := fun ξ i r ↦ ξ (i, r)
  let ψInv : (Fin n → Fin d₀ → ℝ) → (Fin n × Fin d₀ → ℝ) := fun y p ↦ y p.1 p.2
  have hψ : Measurable ψ := by fun_prop
  have hψInv : Measurable ψInv := by fun_prop
  let ν₁ : Measure (Fin n × Fin d₀ → ℝ) :=
    Measure.pi fun _ : Fin n × Fin d₀ ↦ gaussianReal 0 1
  let ν₂ : Measure (Fin n → Fin d₀ → ℝ) :=
    Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d₀ ↦ gaussianReal 0 1
  have hmapInv : ν₂.map ψInv = ν₁ := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply hψInv (MeasurableSet.univ_pi ht)]
    have hpre : ψInv ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun r : Fin d₀ ↦ t (i, r))) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, ψInv,
        Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin d₀ ↦ gaussianReal 0 1 (t p))).symm
  calc ν₁.map ψ = (ν₂.map ψInv).map ψ := by rw [hmapInv]
    _ = ν₂.map (ψ ∘ ψInv) := Measure.map_map hψ hψInv
    _ = ν₂.map id := by congr 1
    _ = ν₂ := Measure.map_id

private lemma pi_gaussianReal_prod_map_linear (n d₀ : ℕ) (L : Matrix (Fin d₀) (Fin d₀) ℝ)
    {S₀ : Matrix (Fin d₀) (Fin d₀) ℝ} (hLL : L * Lᵀ = S₀) :
    (Measure.pi fun _ : Fin n × Fin d₀ ↦ gaussianReal 0 1).map
        (fun (ξ : Fin n × Fin d₀ → ℝ) (i : Fin n) ↦
          L.toEuclideanLin (WithLp.toLp 2 (fun r ↦ ξ (i, r)))) =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₀ := by
  let ψ : (Fin n × Fin d₀ → ℝ) → (Fin n → Fin d₀ → ℝ) := fun ξ i r ↦ ξ (i, r)
  let Φ₁ : (Fin d₀ → ℝ) → EuclideanSpace ℝ (Fin d₀) :=
    fun x ↦ L.toEuclideanLin (WithLp.toLp 2 x)
  have hΦ₁ : Measurable Φ₁ := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hsingle :
      (Measure.pi fun _ : Fin d₀ ↦ gaussianReal 0 1).map Φ₁ = multivariateGaussian 0 S₀ := by
    have hcomp : Φ₁ = L.toEuclideanLin ∘ WithLp.toLp 2 := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have h1 := (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin d₀))).symm
    simp only [PiLp.zero_apply] at h1
    rw [h1]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d₀)) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ (Fin d₀))
    simp only [map_zero, add_zero, Matrix.mul_one] at haff
    simpa [hLL] using haff
  have hpi :
      ((Measure.pi fun _ : Fin n × Fin d₀ ↦ gaussianReal 0 1).map ψ).map
          (fun y i ↦ Φ₁ (y i)) =
        Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₀ := by
    rw [pi_gaussianReal_prod_map_curry,
      Measure.pi_map_pi (fun _ ↦ hΦ₁.aemeasurable)]
    simp only [hsingle]
  rw [Measure.map_map (by fun_prop) hψ] at hpi
  exact hpi

private lemma integral_norm_pi_weighted_gaussian_le {d₀ : ℕ} {lam : Fin d₀ → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) :
    ∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖
        ∂(Measure.pi fun r : Fin d₀ ↦ gaussianReal 0 (Real.toNNReal (lam r))) ≤
      Real.sqrt (∑ r : Fin d₀, lam r) := by
  let γ : Measure (Fin d₀ → ℝ) :=
    Measure.pi fun r : Fin d₀ ↦ gaussianReal 0 (Real.toNNReal (lam r))
  let D : Matrix (Fin d₀) (Fin d₀) ℝ := Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
  have hγ_map :
      (Measure.pi fun _ : Fin d₀ ↦ gaussianReal 0 1).map (fun ξ ↦ D.mulVec ξ) = γ := by
    have hD : (fun ξ : Fin d₀ → ℝ ↦ D.mulVec ξ) = fun ξ r ↦ Real.sqrt (lam r) * ξ r := by
      ext ξ r
      simp [D, Matrix.mulVec_diagonal]
    rw [hD]
    exact map_mul_sqrt_pi_gaussianReal hlam
  have hD_meas : Measurable (fun ξ : Fin d₀ → ℝ ↦ D.mulVec ξ) := by fun_prop
  have hsq_int : Integrable (fun g : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ 2) γ := by
    rw [← hγ_map, integrable_map_measure (by fun_prop) hD_meas.aemeasurable]
    simpa [Function.comp_def, Real.rpow_two] using
      integrable_norm_mulVec_rpow_pi_gaussianReal D (by norm_num : (1 : ℝ) ≤ 2)
  have hsq_val : ∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 ∂γ = ∑ r : Fin d₀, lam r := by
    rw [← hγ_map, integral_map hD_meas.aemeasurable (by fun_prop)]
    have heq : (fun ξ : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 (D.mulVec ξ)‖ ^ 2) =
        fun ξ ↦ ‖WithLp.toLp 2 (D.mulVec ξ)‖ ^ 2 := rfl
    rw [heq, integral_norm_sq_mulVec_pi_gaussianReal D, Matrix.matrixFrobNorm_sq]
    simp only [D, Matrix.diagonal_apply]
    calc ∑ i : Fin d₀, ∑ j : Fin d₀, ‖if i = j then Real.sqrt (lam i) else 0‖ ^ 2
        = ∑ i : Fin d₀, Real.sqrt (lam i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
      _ = ∑ i : Fin d₀, lam i :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hlam i)
  have h1_int : Integrable (fun g : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 g‖) γ := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono (by fun_prop)
      (ae_of_all _ fun g ↦ ?_)
    have hn : 0 ≤ ‖WithLp.toLp 2 g‖ := norm_nonneg _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hn]
    calc ‖WithLp.toLp 2 g‖ ≤ 1 + ‖WithLp.toLp 2 g‖ ^ 2 := by
          nlinarith [sq_nonneg (‖WithLp.toLp 2 g‖ - 1)]
      _ ≤ |1 + ‖WithLp.toLp 2 g‖ ^ 2| := le_abs_self _
  set c : ℝ := ∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ∂γ
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar_int : Integrable (fun g : Fin d₀ → ℝ ↦ (‖WithLp.toLp 2 g‖ - c) ^ 2) γ := by
    have hfun : (fun g : Fin d₀ → ℝ ↦ (‖WithLp.toLp 2 g‖ - c) ^ 2) =
        fun g ↦ ‖WithLp.toLp 2 g‖ ^ 2 - 2 * c * ‖WithLp.toLp 2 g‖ + c ^ 2 := by
      ext g; ring
    rw [hfun]
    exact (hsq_int.sub (h1_int.const_mul (2 * c))).add (integrable_const _)
  have hvar_nn : 0 ≤ ∫ g : Fin d₀ → ℝ, (‖WithLp.toLp 2 g‖ - c) ^ 2 ∂γ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ g : Fin d₀ → ℝ, (‖WithLp.toLp 2 g‖ - c) ^ 2 ∂γ =
      (∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 ∂γ) - c ^ 2 := by
    have hfun : (fun g : Fin d₀ → ℝ ↦ (‖WithLp.toLp 2 g‖ - c) ^ 2) =
        fun g ↦ (‖WithLp.toLp 2 g‖ ^ 2 + (-2 * c) * ‖WithLp.toLp 2 g‖) + c ^ 2 := by
      ext g; ring
    have hint1 :
        ∫ g : Fin d₀ → ℝ, (‖WithLp.toLp 2 g‖ ^ 2 + (-2 * c) * ‖WithLp.toLp 2 g‖) + c ^ 2 ∂γ =
          (∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 + (-2 * c) * ‖WithLp.toLp 2 g‖ ∂γ) +
            ∫ _ : Fin d₀ → ℝ, c ^ 2 ∂γ :=
      integral_add (hsq_int.add (h1_int.const_mul (-2 * c))) (integrable_const _)
    have hint2 :
        ∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 + (-2 * c) * ‖WithLp.toLp 2 g‖ ∂γ =
          (∫ g : Fin d₀ → ℝ, ‖WithLp.toLp 2 g‖ ^ 2 ∂γ) +
            ∫ g : Fin d₀ → ℝ, (-2 * c) * ‖WithLp.toLp 2 g‖ ∂γ :=
      integral_add hsq_int (h1_int.const_mul (-2 * c))
    rw [hfun, hint1, hint2, integral_const_mul, integral_const]
    simp [c]
    ring
  have hcsq : c ^ 2 ≤ ∑ r : Fin d₀, lam r := by linarith [hvar_nn, hvar_eq, hsq_val]
  exact Real.le_sqrt_of_sq_le hcsq

end CouplingHelpers

/-! ### 3. Gaussian Chaos Reduction and `L^q` Chaining Bound -/

section ChaosReduction

private noncomputable def chaosMat (n : ℕ) {d₀ : ℕ} (lam u : Fin d₀ → ℝ) :
    Matrix (Fin n) (Fin n × Fin d₀) ℝ :=
  Matrix.of fun i p ↦
    if i = p.1 then Real.sqrt (n : ℝ)⁻¹ * (Real.sqrt (lam p.2) * u p.2) else 0

private lemma chaosMat_sub (n : ℕ) {d₀ : ℕ} (lam u v : Fin d₀ → ℝ) :
    chaosMat n lam u - chaosMat n lam v = chaosMat n lam (u - v) := by
  ext i p
  by_cases h : i = p.1 <;> simp [chaosMat, h]
  ring

private lemma chaosMat_frobNorm_sq {n d₀ : ℕ} (hn : 0 < n) (lam u : Fin d₀ → ℝ) :
    Matrix.matrixFrobNorm (chaosMat n lam u) ^ 2 =
      ∑ r : Fin d₀, Real.sqrt (lam r) ^ 2 * u r ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Matrix.matrixFrobNorm_sq]
  simp only [chaosMat, Matrix.of_apply, Fintype.sum_prod_type]
  have hrow (i : Fin n) :
      (∑ j : Fin n, ∑ r : Fin d₀,
          ‖if i = j then Real.sqrt (n : ℝ)⁻¹ * (Real.sqrt (lam r) * u r) else 0‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ r : Fin d₀, Real.sqrt (lam r) ^ 2 * u r ^ 2 := by
    have hinner : ∀ j : Fin n,
        (∑ r : Fin d₀,
          ‖if i = j then Real.sqrt (n : ℝ)⁻¹ * (Real.sqrt (lam r) * u r) else 0‖ ^ 2) =
        if i = j then (n : ℝ)⁻¹ * ∑ r : Fin d₀, Real.sqrt (lam r) ^ 2 * u r ^ 2 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (inv_nonneg.mpr hn_pos.le), ← Finset.mul_sum]
      · simp [hij]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

private lemma chaosMat_l2_opNorm_le (n : ℕ) {d₀ : ℕ} {lam : Fin d₀ → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (u : Fin d₀ → ℝ) :
    ‖chaosMat n lam u‖ ≤
      Real.sqrt (n : ℝ)⁻¹ * weightedEuclideanDist lam u 0 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (weightedEuclideanDist_nonneg _ _ _)) fun ξ ↦ ?_
  change ‖(chaosMat n lam u).toEuclideanLin ξ‖ ≤ _
  have hcs (i : Fin n) :
      ((chaosMat n lam u).mulVec ξ.ofLp i) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ r : Fin d₀, lam r * u r ^ 2) * ∑ r : Fin d₀, ξ (i, r) ^ 2 := by
    have hval : (chaosMat n lam u).mulVec ξ.ofLp i =
        Real.sqrt (n : ℝ)⁻¹ * ∑ r : Fin d₀, (Real.sqrt (lam r) * u r) * ξ (i, r) := by
      simp only [Matrix.mulVec, dotProduct, chaosMat, Matrix.of_apply, Fintype.sum_prod_type]
      have hterm (j : Fin n) :
          (∑ r : Fin d₀,
            (if i = j then Real.sqrt (n : ℝ)⁻¹ * (Real.sqrt (lam r) * u r) else 0) *
              ξ (j, r)) =
          if i = j then Real.sqrt (n : ℝ)⁻¹ *
            ∑ r : Fin d₀, (Real.sqrt (lam r) * u r) * ξ (i, r) else 0 := by
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        · simp [hij]
      simp_rw [hterm]
      simp
    rw [hval, mul_pow, Real.sq_sqrt (by positivity)]
    have hcs_r := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r : Fin d₀ ↦ Real.sqrt (lam r) * u r) (fun r : Fin d₀ ↦ ξ (i, r))
    have hleft :
        ∑ r : Fin d₀, (Real.sqrt (lam r) * u r) ^ 2 = ∑ r : Fin d₀, lam r * u r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam r)]
    rw [hleft] at hcs_r
    calc (n : ℝ)⁻¹ * (∑ r : Fin d₀, Real.sqrt (lam r) * u r * ξ (i, r)) ^ 2
        ≤ (n : ℝ)⁻¹ * ((∑ r : Fin d₀, lam r * u r ^ 2) * ∑ r : Fin d₀, ξ (i, r) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_r (by positivity)
      _ = ((n : ℝ)⁻¹ * ∑ r : Fin d₀, lam r * u r ^ 2) * ∑ r : Fin d₀, ξ (i, r) ^ 2 := by
          ring
  have hsq : ‖(chaosMat n lam u).toEuclideanLin ξ‖ ^ 2 ≤
      (Real.sqrt (n : ℝ)⁻¹ * weightedEuclideanDist lam u 0 * ‖ξ‖) ^ 2 := by
    have h1 : ‖(chaosMat n lam u).toEuclideanLin ξ‖ ^ 2 =
        ∑ i : Fin n, ((chaosMat n lam u).mulVec ξ.ofLp i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    have h2 : ‖ξ‖ ^ 2 = ∑ i : Fin n, ∑ r : Fin d₀, ξ (i, r) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity), weightedEuclideanDist_def]
    simp only [Pi.zero_apply, sub_zero]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (sq_nonneg _)), h2,
      Finset.mul_sum]
    calc ∑ i : Fin n, ((chaosMat n lam u).mulVec ξ.ofLp i) ^ 2
        ≤ ∑ i : Fin n,
            ((n : ℝ)⁻¹ * ∑ r : Fin d₀, lam r * u r ^ 2) * ∑ r : Fin d₀, ξ (i, r) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = ∑ i : Fin n,
            (n : ℝ)⁻¹ * (∑ r : Fin d₀, lam r * u r ^ 2) * ∑ r : Fin d₀, ξ (i, r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  nlinarith [norm_nonneg ((chaosMat n lam u).toEuclideanLin ξ),
    show 0 ≤ Real.sqrt (n : ℝ)⁻¹ * weightedEuclideanDist lam u 0 * ‖ξ‖ by
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (weightedEuclideanDist_nonneg _ _ _))
        (norm_nonneg _)]

private lemma chaosMat_l2_opNorm_sub_le (n : ℕ) {d₀ : ℕ} {lam : Fin d₀ → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (u v : Fin d₀ → ℝ) :
    ‖chaosMat n lam u - chaosMat n lam v‖ ≤
      Real.sqrt (n : ℝ)⁻¹ * weightedEuclideanDist lam u v := by
  rw [chaosMat_sub]
  refine (chaosMat_l2_opNorm_le n hlam (u - v)).trans_eq ?_
  simp only [weightedEuclideanDist_def, Pi.sub_apply, Pi.zero_apply, sub_zero]

private lemma chaosMat_chaos_identity {n d₀ : ℕ} (hn : 0 < n)
    {S₀ : Matrix (Fin d₀) (Fin d₀) ℝ} (hS₀ : S₀.PosSemidef)
    (u : Fin d₀ → ℝ) (ξ : Fin n × Fin d₀ → ℝ) :
    let U : Matrix (Fin d₀) (Fin d₀) ℝ :=
      (hS₀.isHermitian.eigenvectorUnitary : Matrix (Fin d₀) (Fin d₀) ℝ)
    let lam : Fin d₀ → ℝ := hS₀.isHermitian.eigenvalues
    let L : Matrix (Fin d₀) (Fin d₀) ℝ := U * Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
    let X : Fin n → Fin d₀ → ℝ := fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k
    ‖WithLp.toLp 2 ((chaosMat n lam u).mulVec ξ)‖ ^ 2 -
        Matrix.matrixFrobNorm (chaosMat n lam u) ^ 2 =
      (U.mulVec u) ⬝ᵥ (uncenteredSampleCov X - S₀).mulVec (U.mulVec u) := by
  intro U lam L X
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS₀.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hS₀_spec : S₀ = U * Matrix.diagonal lam * Uᵀ := by
    have h := hS₀.isHermitian.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using h
  have hdotX (i : Fin n) :
      (U.mulVec u) ⬝ᵥ X i = ∑ r : Fin d₀, Real.sqrt (lam r) * u r * ξ (i, r) := by
    have hXi : X i = U.mulVec (fun r ↦ Real.sqrt (lam r) * ξ (i, r)) := by
      change (U * Matrix.diagonal fun r ↦ Real.sqrt (lam r)).mulVec (fun r ↦ ξ (i, r)) = _
      rw [← Matrix.mulVec_mulVec]
      congr 1
      ext r
      rw [Matrix.mulVec_diagonal]
    rw [hXi, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose U u,
      Matrix.vecMul_vecMul, hUtU, Matrix.vecMul_one]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hterm1 : ‖WithLp.toLp 2 ((chaosMat n lam u).mulVec ξ)‖ ^ 2 =
      (U.mulVec u) ⬝ᵥ (uncenteredSampleCov X).mulVec (U.mulVec u) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrow (i : Fin n) :
        ((chaosMat n lam u).mulVec ξ i) ^ 2 = (n : ℝ)⁻¹ * ((U.mulVec u) ⬝ᵥ X i) ^ 2 := by
      have hval : (chaosMat n lam u).mulVec ξ i =
          Real.sqrt (n : ℝ)⁻¹ * ∑ r : Fin d₀, Real.sqrt (lam r) * u r * ξ (i, r) := by
        simp only [Matrix.mulVec, dotProduct, chaosMat, Matrix.of_apply, Fintype.sum_prod_type]
        have hpart (j : Fin n) :
            (∑ r : Fin d₀,
              (if i = j then Real.sqrt (n : ℝ)⁻¹ * (Real.sqrt (lam r) * u r) else 0) *
                ξ (j, r)) =
            if i = j then Real.sqrt (n : ℝ)⁻¹ *
              ∑ r : Fin d₀, Real.sqrt (lam r) * u r * ξ (i, r) else 0 := by
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          · simp [hij]
        simp_rw [hpart]
        simp
      rw [hval, mul_pow, Real.sq_sqrt (by positivity), hdotX i]
    simp_rw [hrow, ← Finset.mul_sum]
    have hquad : (U.mulVec u) ⬝ᵥ (uncenteredSampleCov X).mulVec (U.mulVec u) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((U.mulVec u) ⬝ᵥ X i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, uncenteredSampleCov_apply]
      calc ∑ k : Fin d₀, U.mulVec u k *
              ∑ l : Fin d₀, ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k * X i l) * U.mulVec u l
          = ∑ k : Fin d₀, ∑ l : Fin d₀, ∑ i : Fin n,
              (n : ℝ)⁻¹ * ((U.mulVec u k * X i k) * (U.mulVec u l * X i l)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, ∑ k : Fin d₀, ∑ l : Fin d₀,
              (n : ℝ)⁻¹ * ((U.mulVec u k * X i k) * (U.mulVec u l * X i l)) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin d₀, U.mulVec u k * X i k) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
    exact hquad.symm
  have hterm2 : Matrix.matrixFrobNorm (chaosMat n lam u) ^ 2 =
      (U.mulVec u) ⬝ᵥ S₀.mulVec (U.mulVec u) := by
    rw [chaosMat_frobNorm_sq hn lam u]
    have hR : (U.mulVec u) ⬝ᵥ S₀.mulVec (U.mulVec u) =
        ∑ r : Fin d₀, lam r * u r ^ 2 := by
      conv_lhs => rw [hS₀_spec]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal lam) Uᵀ U,
        hUtU, Matrix.mul_one, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose U u,
        Matrix.vecMul_vecMul, hUtU, Matrix.vecMul_one]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hR]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Real.sq_sqrt (hS₀.eigenvalues_nonneg r)]
  rw [hterm1, hterm2, Matrix.sub_mulVec, dotProduct_sub]

private lemma opNorm_sub_le_matrixChaosSup {n d₀ : ℕ} (hn : 0 < n)
    {S₀ : Matrix (Fin d₀) (Fin d₀) ℝ} (hS₀ : S₀.PosSemidef) (hS₀_ne : S₀ ≠ 0)
    (ξ : Fin n × Fin d₀ → ℝ) :
    let U : Matrix (Fin d₀) (Fin d₀) ℝ :=
      (hS₀.isHermitian.eigenvectorUnitary : Matrix (Fin d₀) (Fin d₀) ℝ)
    let lam : Fin d₀ → ℝ := hS₀.isHermitian.eigenvalues
    let L : Matrix (Fin d₀) (Fin d₀) ℝ := U * Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
    let X : Fin n → Fin d₀ → ℝ := fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k
    let T : Set (Fin d₀ → ℝ) := {u | ‖WithLp.toLp 2 u‖ ≤ 1}
    let 𝒜 : Set (Matrix (Fin n) (Fin n × Fin d₀) ℝ) := chaosMat n lam '' T
    ‖uncenteredSampleCov X - S₀‖ ≤ matrixChaosSup 𝒜 ξ := by
  intro U lam L X T 𝒜
  have hne : Nonempty (Fin d₀) := by
    by_contra h
    have hem : IsEmpty (Fin d₀) := not_nonempty_iff.mp h
    exact hS₀_ne (Subsingleton.elim _ _)
  have hlam : ∀ r, 0 ≤ lam r := hS₀.eigenvalues_nonneg
  have h𝒜_bdd : Bornology.IsBounded 𝒜 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin n × Fin d₀) ℝ)]
    refine ⟨Real.sqrt (n : ℝ)⁻¹ * Real.sqrt ‖S₀‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw : weightedEuclideanDist lam u 0 ≤ Real.sqrt ‖S₀‖ := by
      rw [weightedEuclideanDist_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Pi.zero_apply, sub_zero]
      calc ∑ r : Fin d₀, lam r * u r ^ 2
          ≤ ∑ r : Fin d₀, ‖S₀‖ * u r ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hle : lam r ≤ ‖S₀‖ :=
              (hS₀.isHermitian.le_lambdaMax_eigenvalues r).trans_eq hS₀.lambdaMax_eq_norm
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = ‖S₀‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        _ ≤ ‖S₀‖ * 1 ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
              (norm_nonneg _)
        _ = ‖S₀‖ := by ring
    exact (chaosMat_l2_opNorm_le n hlam u).trans
      (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _))
  let M := uncenteredSampleCov X - S₀
  have hM_symm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (uncenteredSampleCov X - S₀)ᵀ = uncenteredSampleCov X - S₀
    rw [Matrix.transpose_sub, (uncenteredSampleCov_isSymm X).eq]
    congr 1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.isHermitian.eq
  have hM_norm : ‖M‖ = ‖hM_symm.eigenvalues‖ := hM_symm.l2_opNorm_eq_norm_eigenvalues
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_mem_eq_sup' (Finset.univ_nonempty)
    (fun i : Fin d₀ ↦ ‖hM_symm.eigenvalues i‖)
  have hnorm_eq : ‖M‖ = |hM_symm.eigenvalues i₀| := by
    rw [hM_norm, Pi.norm_def]
    simp only [Real.norm_eq_abs] at hi₀ ⊢
    have hsup : Finset.univ.sup (fun i : Fin d₀ ↦ ‖hM_symm.eigenvalues i‖₊) =
        ‖hM_symm.eigenvalues i₀‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        have hle := Finset.le_sup' (fun j : Fin d₀ ↦ |hM_symm.eigenvalues j|) (Finset.mem_univ i)
        rw [hi₀] at hle
        exact_mod_cast hle
      · exact Finset.le_sup (f := fun i : Fin d₀ ↦ ‖hM_symm.eigenvalues i‖₊) (Finset.mem_univ i₀)
    rw [hsup]
    simp
  let v : EuclideanSpace ℝ (Fin d₀) := hM_symm.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hM_symm.eigenvectorBasis.norm_eq_one i₀
  have hv_dot : v.ofLp ⬝ᵥ M.mulVec v.ofLp = hM_symm.eigenvalues i₀ := by
    have heig : M.mulVec v.ofLp = (hM_symm.eigenvalues i₀) • v.ofLp :=
      hM_symm.mulVec_eigenvectorBasis i₀
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [hsq, hv_norm, one_pow]
    rw [hvv, mul_one]
  let u : Fin d₀ → ℝ := Uᵀ.mulVec v.ofLp
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS₀.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUu : U.mulVec u = v.ofLp := by
    rw [show u = Uᵀ.mulVec v.ofLp from rfl, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hu_mem : u ∈ T := by
    change ‖WithLp.toLp 2 u‖ ≤ 1
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdot : ∑ r : Fin d₀, u r ^ 2 = u ⬝ᵥ u := by simp [dotProduct, sq]
      rw [hdot]
      calc (Uᵀ.mulVec v.ofLp) ⬝ᵥ (Uᵀ.mulVec v.ofLp)
          = v.ofLp ⬝ᵥ U.mulVec (Uᵀ.mulVec v.ofLp) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ = v.ofLp ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
        _ = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp [dotProduct, sq]
        _ = 1 := by rw [hv_norm, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hid := chaosMat_chaos_identity hn hS₀ u ξ
  dsimp only at hid
  rw [hnorm_eq, ← hv_dot, ← hUu, ← hid]
  exact abs_norm_sq_sub_frob_le_matrixChaosSup h𝒜_bdd ⟨u, hu_mem, rfl⟩ ξ

private lemma exists_dense_seq_in_matrix_set {m k : Type*} [Finite m] [Finite k]
    {𝒜 : Set (Matrix m k ℝ)} (h𝒜 : 𝒜.Nonempty) :
    ∃ f : ℕ → Matrix m k ℝ, (∀ n, f n ∈ 𝒜) ∧ 𝒜 ⊆ closure (Set.range f) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite k
  have : ProperSpace (Matrix m k ℝ) := FiniteDimensional.proper ℝ (Matrix m k ℝ)
  have : Nonempty ↥𝒜 := ⟨⟨h𝒜.choose, h𝒜.choose_spec⟩⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥𝒜)
  obtain ⟨g, hg⟩ := hD_count.exists_eq_range hD_dense.nonempty
  refine ⟨fun n ↦ (g n : Matrix m k ℝ), fun n ↦ (g n).2, fun A hA ↦ Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨A, hA⟩) ε hε
  rw [hg] at hyD
  obtain ⟨n, rfl⟩ := hyD
  exact ⟨(g n : Matrix m k ℝ), ⟨n, rfl⟩, hy_dist⟩

private lemma tendsto_finset_chaos_sup {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {𝒜 : Set (Matrix m k ℝ)} (hbdd : Bornology.IsBounded 𝒜) {f : ℕ → Matrix m k ℝ}
    (hf_mem : ∀ n, f n ∈ 𝒜) (hf_dense : 𝒜 ⊆ closure (Set.range f)) (ξ : k → ℝ) :
    let F : ℕ → Finset (Matrix m k ℝ) := fun N ↦ by
      classical exact (Finset.range (N + 1)).image f
    let hFne : ∀ N, (F N).Nonempty := fun N ↦ by
      classical exact ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
    Tendsto (fun N ↦ (F N).sup' (hFne N) fun A ↦
        |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|)
      atTop (𝓝 (matrixChaosSup 𝒜 ξ)) := by
  classical
  intro F hFne
  set φ : Matrix m k ℝ → ℝ :=
    fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|
  have hcont : Continuous φ := by
    have hmul : Continuous (fun A : Matrix m k ℝ ↦ WithLp.toLp 2 (A.mulVec ξ)) :=
      (EuclideanSpace.equiv m ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
        change Continuous (fun A : Matrix m k ℝ ↦ ∑ j : k, A i j * ξ j); fun_prop
    exact ((hmul.norm.pow 2).sub (Matrix.continuous_matrixFrobNorm.pow 2)).abs
  have hS_le : ∀ N, (F N).sup' (hFne N) φ ≤ matrixChaosSup 𝒜 ξ := fun N ↦
    Finset.sup'_le (hFne N) _ fun A hA ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hA
      exact abs_norm_sq_sub_frob_le_matrixChaosSup hbdd (hf_mem n) ξ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_gt⟩ := (lt_csSup_iff (bddAbove_chaos_image hbdd ξ)
    ⟨φ (f 0), f 0, hf_mem 0, rfl⟩).mp
    (show matrixChaosSup 𝒜 ξ - ε < sSup (φ '' 𝒜) by rw [← matrixChaosSup_def]; linarith)
  obtain ⟨_, ⟨hgt, ⟨n, rfl⟩⟩⟩ := mem_closure_iff.mp (hf_dense hA) _
    (isOpen_Ioi.preimage hcont) hA_gt
  refine ⟨n, fun N hN ↦ ?_⟩
  have hge := lt_of_lt_of_le hgt (Finset.le_sup' (s := F N) (f := φ)
    (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hS_le N))]
  linarith

private lemma canonical_eLpNorm_uncenteredSampleCov_sub_le {n d₀ : ℕ} (hn : 0 < n)
    {S₀ : Matrix (Fin d₀) (Fin d₀) ℝ} (hS₀ : S₀.PosSemidef) (hS₀_ne : S₀ ≠ 0)
    {q : ℝ} (hq : 1 ≤ q) :
    let U : Matrix (Fin d₀) (Fin d₀) ℝ :=
      (hS₀.isHermitian.eigenvectorUnitary : Matrix (Fin d₀) (Fin d₀) ℝ)
    let lam : Fin d₀ → ℝ := hS₀.isHermitian.eigenvalues
    let L : Matrix (Fin d₀) (Fin d₀) ℝ := U * Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
    let μ : Measure (Fin n × Fin d₀ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    eLpNorm (fun ξ ↦
        ‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖)
        (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal
        (gaussianSampleCovLqConst q * ‖S₀‖ *
          max (Real.sqrt (effectiveDim S₀ / n)) (effectiveDim S₀ / n)) := by
  classical
  intro U lam L μ
  let T : Set (Fin d₀ → ℝ) := {u | ‖WithLp.toLp 2 u‖ ≤ 1}
  let 𝒜 : Set (Matrix (Fin n) (Fin n × Fin d₀) ℝ) := chaosMat n lam '' T
  have hlam : ∀ r, 0 ≤ lam r := hS₀.eigenvalues_nonneg
  have hTne : T.Nonempty := ⟨0, by simp [T]⟩
  have hTbdd : Bornology.IsBounded T := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d₀ → ℝ)]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    exact (PiLp.norm_apply_le (WithLp.toLp 2 u) r).trans hu
  have h𝒜_ne : 𝒜.Nonempty := hTne.image (chaosMat n lam)
  have hw_bd (u : Fin d₀ → ℝ) (hu : u ∈ T) :
      weightedEuclideanDist lam u 0 ≤ Real.sqrt ‖S₀‖ := by
    rw [weightedEuclideanDist_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Pi.zero_apply, sub_zero]
    calc ∑ r : Fin d₀, lam r * u r ^ 2
        ≤ ∑ r : Fin d₀, ‖S₀‖ * u r ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            ((hS₀.isHermitian.le_lambdaMax_eigenvalues r).trans_eq hS₀.lambdaMax_eq_norm)
            (sq_nonneg _)
      _ = ‖S₀‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
      _ ≤ ‖S₀‖ * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (norm_nonneg _)
      _ = ‖S₀‖ := by ring
  have hF_bd (u : Fin d₀ → ℝ) (hu : u ∈ T) :
      Matrix.matrixFrobNorm (chaosMat n lam u) ≤ Real.sqrt ‖S₀‖ := by
    have hsq : Matrix.matrixFrobNorm (chaosMat n lam u) ^ 2 ≤ ‖S₀‖ := by
      rw [chaosMat_frobNorm_sq hn lam u]
      calc ∑ r : Fin d₀, Real.sqrt (lam r) ^ 2 * u r ^ 2
          = ∑ r : Fin d₀, lam r * (u r - 0) ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ by rw [Real.sq_sqrt (hlam r), sub_zero]
        _ ≤ ‖S₀‖ := by
            have h2 := pow_le_pow_left₀ (weightedEuclideanDist_nonneg lam u 0) (hw_bd u hu) 2
            rw [weightedEuclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦
              mul_nonneg (hlam r) (sq_nonneg _)), Real.sq_sqrt (norm_nonneg S₀)] at h2
            exact h2
    exact Real.le_sqrt_of_sq_le hsq
  have hOp_bd (u : Fin d₀ → ℝ) (hu : u ∈ T) :
      ‖chaosMat n lam u‖ ≤ Real.sqrt (‖S₀‖ / (n : ℝ)) := by
    calc ‖chaosMat n lam u‖
        ≤ Real.sqrt (n : ℝ)⁻¹ * weightedEuclideanDist lam u 0 :=
          chaosMat_l2_opNorm_le n hlam u
      _ ≤ Real.sqrt (n : ℝ)⁻¹ * Real.sqrt ‖S₀‖ :=
          mul_le_mul_of_nonneg_left (hw_bd u hu) (Real.sqrt_nonneg _)
      _ = Real.sqrt (‖S₀‖ / (n : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity), inv_mul_eq_div]
  have h𝒜_bdd : Bornology.IsBounded 𝒜 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin n × Fin d₀) ℝ)]
    refine ⟨Real.sqrt (‖S₀‖ / (n : ℝ)), fun A ⟨u, hu, hAu⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hAu ▸ hOp_bd u hu
  have hdF_le : matrixFrobRadius 𝒜 ≤ Real.sqrt ‖S₀‖ :=
    (matrixFrobRadius_le_iff h𝒜_ne h𝒜_bdd).mpr fun A ⟨u, hu, hAu⟩ ↦ hAu ▸ hF_bd u hu
  have hd₂_le : matrixOpRadius 𝒜 ≤ Real.sqrt (‖S₀‖ / (n : ℝ)) :=
    (matrixOpRadius_le_iff h𝒜_ne h𝒜_bdd).mpr fun A ⟨u, hu, hAu⟩ ↦ hAu ▸ hOp_bd u hu
  have hγ₂_le : gammaFunctional 2 𝒜 matrixOpDist ≤
      (200000000 : ℝ) * Real.sqrt (S₀.trace / (n : ℝ)) := by
    have hfin_T := ennrealGamma_two_weighted_ne_top_of_isBounded hlam hTbdd
    have himg := gammaFunctional_two_matrixOpDist_image_le (m := Fin n) (k := Fin n × Fin d₀)
      (Real.sqrt_nonneg (n : ℝ)⁻¹)
      (fun u _ v _ ↦ chaosMat_l2_opNorm_sub_le n hlam u v) hfin_T
    have hmm := gammaFunctional_two_le_integral_sSup_weighted hlam hTne hTbdd
    let γ : Measure (Fin d₀ → ℝ) :=
      Measure.pi fun r : Fin d₀ ↦ gaussianReal 0 (Real.toNNReal (lam r))
    have hint_sup :
        ∫ g : Fin d₀ → ℝ, sSup ((fun t : Fin d₀ → ℝ ↦ ∑ r : Fin d₀, g r * t r) '' T) ∂γ ≤
          Real.sqrt S₀.trace := by
      have hint_g : Integrable (fun g : Fin d₀ → ℝ ↦ ‖WithLp.toLp 2 g‖) γ := by
        let D : Matrix (Fin d₀) (Fin d₀) ℝ := Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
        have hγ_map : (Measure.pi fun _ : Fin d₀ ↦ gaussianReal 0 1).map
            (fun ξ ↦ D.mulVec ξ) = γ := by
          have hD : (fun ξ : Fin d₀ → ℝ ↦ D.mulVec ξ) = fun ξ r ↦ Real.sqrt (lam r) * ξ r := by
            ext ξ r; simp [D, Matrix.mulVec_diagonal]
          rw [hD]; exact map_mul_sqrt_pi_gaussianReal hlam
        rw [← hγ_map, integrable_map_measure (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def, Real.rpow_one] using
          integrable_norm_mulVec_rpow_pi_gaussianReal D (le_refl (1 : ℝ))
      have hpt (g : Fin d₀ → ℝ) :
          sSup ((fun t : Fin d₀ → ℝ ↦ ∑ r : Fin d₀, g r * t r) '' T) ≤ ‖WithLp.toLp 2 g‖ := by
        refine csSup_le (hTne.image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hinner : ∑ r : Fin d₀, g r * t r =
            inner ℝ (WithLp.toLp 2 g) (WithLp.toLp 2 t) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        dsimp only
        rw [hinner]
        calc inner ℝ (WithLp.toLp 2 g) (WithLp.toLp 2 t)
            ≤ ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 t‖ := real_inner_le_norm _ _
          _ ≤ ‖WithLp.toLp 2 g‖ * 1 :=
              mul_le_mul_of_nonneg_left ht (norm_nonneg _)
          _ = ‖WithLp.toLp 2 g‖ := mul_one _
      have hint_mono := integral_mono (integrable_sSup_weighted_gaussian lam hTne hTbdd)
        hint_g hpt
      have htrace_eq : ∑ r : Fin d₀, lam r = S₀.trace := by
        simpa [lam, RCLike.ofReal_real_eq_id] using hS₀.isHermitian.trace_eq_sum_eigenvalues.symm
      exact hint_mono.trans ((integral_norm_pi_weighted_gaussian_le hlam).trans_eq
        (congrArg Real.sqrt htrace_eq))
    calc gammaFunctional 2 𝒜 matrixOpDist
        ≤ Real.sqrt (n : ℝ)⁻¹ * gammaFunctional 2 T (weightedEuclideanDist lam) := himg
      _ ≤ Real.sqrt (n : ℝ)⁻¹ * ((200000000 : ℝ) * Real.sqrt S₀.trace) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact hmm.trans (mul_le_mul_of_nonneg_left hint_sup (by norm_num))
      _ = (200000000 : ℝ) * Real.sqrt (S₀.trace / (n : ℝ)) := by
          rw [mul_left_comm, ← Real.sqrt_mul (by positivity), inv_mul_eq_div]
  have hr₂_ge : 1 ≤ effectiveDim S₀ := one_le_effectiveDim hS₀ hS₀_ne
  have htr_eq : S₀.trace = ‖S₀‖ * effectiveDim S₀ := trace_eq_l2_opNorm_mul_effectiveDim hS₀
  set r₂ : ℝ := effectiveDim S₀
  set δ : ℝ := Real.sqrt (r₂ / (n : ℝ))
  set η : ℝ := max δ (r₂ / (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_le_η : δ ≤ η := le_max_left _ _
  have hδ_sq_le_η : δ ^ 2 ≤ η := by
    have hsq : δ ^ 2 = r₂ / (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [hsq]
    exact le_max_right _ _
  have hr_inv_le : Real.sqrt (1 / (n : ℝ)) ≤ δ :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hr₂_ge hn_pos.le)
  have hγ₂_bound : gammaFunctional 2 𝒜 matrixOpDist ≤
      (200000000 : ℝ) * Real.sqrt ‖S₀‖ * δ := by
    refine hγ₂_le.trans_eq ?_
    rw [htr_eq, mul_div_assoc, Real.sqrt_mul (norm_nonneg _)]
    ring
  have hd₂_bound : matrixOpRadius 𝒜 ≤ Real.sqrt ‖S₀‖ * δ := by
    refine hd₂_le.trans ?_
    rw [div_eq_mul_one_div, Real.sqrt_mul (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hr_inv_le (Real.sqrt_nonneg _)
  set B : ℝ := gaussianSampleCovLqConst q * ‖S₀‖ * η
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (gaussianSampleCovLqConst_pos hq).le
    (norm_nonneg _)) (le_trans hδ_nn hδ_le_η)
  obtain ⟨f_seq, hf_mem, hf_dense⟩ := exists_dense_seq_in_matrix_set h𝒜_ne
  let F : ℕ → Finset (Matrix (Fin n) (Fin n × Fin d₀) ℝ) :=
    fun N ↦ (Finset.range (N + 1)).image f_seq
  have hFne : ∀ N, (F N).Nonempty := fun N ↦
    ⟨f_seq 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), rfl⟩⟩
  have hFsub : ∀ N, (F N : Set (Matrix (Fin n) (Fin n × Fin d₀) ℝ)) ⊆ 𝒜 := fun N A hA ↦ by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    exact hf_mem m
  let S : ℕ → (Fin n × Fin d₀ → ℝ) → ℝ := fun N ξ ↦
    (F N).sup' (hFne N) fun A ↦ |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|
  have hS_nn : ∀ N ξ, 0 ≤ S N ξ := fun N ξ ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun A ↦
      |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|) (hFne N).choose_spec)
  have hfin_γ : ennrealGamma 2 𝒜 (fun A C ↦ ENNReal.ofReal (matrixOpDist A C)) ≠ ⊤ :=
    ennrealGamma_two_matrixOpDist_ne_top h𝒜_bdd
  have hN_lp : ∀ N : ℕ, (∫ ξ, S N ξ ^ q ∂μ) ^ (1 / q) ≤ B := by
    intro N
    let FN : Set (Matrix (Fin n) (Fin n × Fin d₀) ℝ) := F N
    have hγN := gammaFunctional_mono_finset_subset (p := 2) (d := matrixOpDist) (hFsub N)
      (fun x _ y _ ↦ matrixOpDist_nonneg x y) (fun x _ y _ ↦ matrixOpDist_comm x y)
      (fun x _ y _ z _ ↦ matrixOpDist_triangle x y z) hfin_γ
    have hdFN : matrixFrobRadius FN ≤ matrixFrobRadius 𝒜 :=
      (matrixFrobRadius_le_iff (Finset.coe_nonempty.mpr (hFne N))
        (F N).finite_toSet.isBounded).mpr fun A hA ↦
          matrixFrobNorm_le_matrixFrobRadius h𝒜_bdd (hFsub N hA)
    have hd₂N : matrixOpRadius FN ≤ matrixOpRadius 𝒜 :=
      (matrixOpRadius_le_iff (Finset.coe_nonempty.mpr (hFne N))
        (F N).finite_toSet.isBounded).mpr fun A hA ↦
          l2_opNorm_le_matrixOpRadius h𝒜_bdd (hFsub N hA)
    have hγN_bd : gammaFunctional 2 FN matrixOpDist ≤
        (400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ := by
      linarith [hγN, hγ₂_bound]
    have hdFN_bd : matrixFrobRadius FN ≤ Real.sqrt ‖S₀‖ := hdFN.trans hdF_le
    have hd₂N_bd : matrixOpRadius FN ≤ Real.sqrt ‖S₀‖ * δ := hd₂N.trans hd₂_bound
    have hγN_nn := gammaFunctional_nonneg 2 FN matrixOpDist
    have hdFN_nn := matrixFrobRadius_nonneg FN
    have hd₂N_nn := matrixOpRadius_nonneg FN
    have hE_bd : gammaFunctional 2 FN matrixOpDist *
          (gammaFunctional 2 FN matrixOpDist + matrixFrobRadius FN) +
        matrixFrobRadius FN * matrixOpRadius FN ≤
          (400000000 ^ 2 + 400000000 + 1) * ‖S₀‖ * η := by
      have h1 : gammaFunctional 2 FN matrixOpDist *
            (gammaFunctional 2 FN matrixOpDist + matrixFrobRadius FN) ≤
          ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ) *
            ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ + Real.sqrt ‖S₀‖) :=
        mul_le_mul hγN_bd (add_le_add hγN_bd hdFN_bd) (add_nonneg hγN_nn hdFN_nn) (by positivity)
      have h2 : matrixFrobRadius FN * matrixOpRadius FN ≤
          Real.sqrt ‖S₀‖ * (Real.sqrt ‖S₀‖ * δ) :=
        mul_le_mul hdFN_bd hd₂N_bd hd₂N_nn (Real.sqrt_nonneg _)
      have hsqS : Real.sqrt ‖S₀‖ * Real.sqrt ‖S₀‖ = ‖S₀‖ := Real.mul_self_sqrt (norm_nonneg _)
      have hpow1 : ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ) *
            ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ + Real.sqrt ‖S₀‖) +
          Real.sqrt ‖S₀‖ * (Real.sqrt ‖S₀‖ * δ) =
          ‖S₀‖ * (400000000 ^ 2 * δ ^ 2 + 400000001 * δ) := by
        calc _ = (Real.sqrt ‖S₀‖ * Real.sqrt ‖S₀‖) *
                (400000000 ^ 2 * δ ^ 2 + 400000001 * δ) := by ring
          _ = ‖S₀‖ * (400000000 ^ 2 * δ ^ 2 + 400000001 * δ) := by rw [hsqS]
      have hpow2 : 400000000 ^ 2 * δ ^ 2 + 400000001 * δ ≤
          (400000000 ^ 2 + 400000000 + 1) * η := by
        nlinarith [hδ_sq_le_η, hδ_le_η]
      calc _ ≤ ‖S₀‖ * (400000000 ^ 2 * δ ^ 2 + 400000001 * δ) := by linarith [h1, h2, hpow1]
        _ ≤ ‖S₀‖ * ((400000000 ^ 2 + 400000000 + 1) * η) :=
            mul_le_mul_of_nonneg_left hpow2 (norm_nonneg _)
        _ = (400000000 ^ 2 + 400000000 + 1) * ‖S₀‖ * η := by ring
    have hV_bd : matrixOpRadius FN *
          (gammaFunctional 2 FN matrixOpDist + matrixFrobRadius FN) ≤
        400000001 * ‖S₀‖ * η := by
      have h1 : matrixOpRadius FN *
            (gammaFunctional 2 FN matrixOpDist + matrixFrobRadius FN) ≤
          (Real.sqrt ‖S₀‖ * δ) *
            ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ + Real.sqrt ‖S₀‖) :=
        mul_le_mul hd₂N_bd (add_le_add hγN_bd hdFN_bd) (add_nonneg hγN_nn hdFN_nn) (by positivity)
      have hsqS : Real.sqrt ‖S₀‖ * Real.sqrt ‖S₀‖ = ‖S₀‖ := Real.mul_self_sqrt (norm_nonneg _)
      have hpow1 : (Real.sqrt ‖S₀‖ * δ) *
            ((400000000 : ℝ) * Real.sqrt ‖S₀‖ * δ + Real.sqrt ‖S₀‖) =
          ‖S₀‖ * (400000000 * δ ^ 2 + δ) := by
        calc _ = (Real.sqrt ‖S₀‖ * Real.sqrt ‖S₀‖) * (400000000 * δ ^ 2 + δ) := by ring
          _ = ‖S₀‖ * (400000000 * δ ^ 2 + δ) := by rw [hsqS]
      have hpow2 : 400000000 * δ ^ 2 + δ ≤ 400000001 * η := by nlinarith [hδ_sq_le_η, hδ_le_η]
      calc _ ≤ ‖S₀‖ * (400000000 * δ ^ 2 + δ) := h1.trans_eq hpow1
        _ ≤ ‖S₀‖ * (400000001 * η) := mul_le_mul_of_nonneg_left hpow2 (norm_nonneg _)
        _ = 400000001 * ‖S₀‖ * η := by ring
    have hU_bd : matrixOpRadius FN ^ 2 ≤ ‖S₀‖ * η := by
      have h1 : matrixOpRadius FN ^ 2 ≤ (Real.sqrt ‖S₀‖ * δ) ^ 2 :=
        pow_le_pow_left₀ hd₂N_nn hd₂N_bd 2
      have h2 : (Real.sqrt ‖S₀‖ * δ) ^ 2 = ‖S₀‖ * δ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hδ_sq_le_η (norm_nonneg _))
    have hbase := finset_real_gaussianChaos_lp_le (hFne N) hq
    dsimp only at hbase
    have hq_nn : 0 ≤ q := by linarith
    have hsqq_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    refine hbase.trans ?_
    dsimp only [B]
    rw [gaussianSampleCovLqConst_def]
    have h1 := mul_le_mul_of_nonneg_left hE_bd (by norm_num : (0 : ℝ) ≤ 21000)
    have h2 := mul_le_mul_of_nonneg_left hV_bd (by positivity : 0 ≤ 64 * Real.sqrt q)
    have h3 := mul_le_mul_of_nonneg_left hU_bd (by positivity : 0 ≤ 256 * q)
    linarith
  have hq_pos : 0 < q := by linarith
  have hN_lint : ∀ N : ℕ, ∫⁻ ξ, ENNReal.ofReal (S N ξ ^ q) ∂μ ≤ ENNReal.ofReal (B ^ q) := by
    intro N
    have hint : Integrable (fun ξ ↦ S N ξ ^ q) μ := integrable_finset_chaos_rpow (hFne N) hq
    have hpow : ∫ ξ, S N ξ ^ q ∂μ ≤ B ^ q := by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hS_nn N ξ) q) _)
        (hN_lp N) hq_pos.le
      rwa [← Real.rpow_mul (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hS_nn N ξ) q),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hS_nn N ξ) q)]
    exact ENNReal.ofReal_le_ofReal hpow
  have htend :
      Tendsto (fun N ↦ ∫⁻ ξ, ENNReal.ofReal (S N ξ ^ q) ∂μ) atTop
        (𝓝 (∫⁻ ξ, ENNReal.ofReal (matrixChaosSup 𝒜 ξ ^ q) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ (ae_of_all _ fun ξ i j hij ↦ ?_)
      (ae_of_all _ fun ξ ↦ ?_)
    · intro N
      have hcont_S : Continuous (S N) := by
        refine Continuous.finset_sup'_apply (hFne N) fun A _ ↦ ?_
        have hmul : Continuous (fun ξ : Fin n × Fin d₀ → ℝ ↦ WithLp.toLp 2 (A.mulVec ξ)) :=
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
            change Continuous (fun ξ : Fin n × Fin d₀ → ℝ ↦ ∑ j : Fin n × Fin d₀, A i j * ξ j)
            fun_prop
        exact ((hmul.norm.pow 2).sub continuous_const).abs
      exact (ENNReal.continuous_ofReal.comp
        (hcont_S.rpow_const fun _ ↦ Or.inr hq_pos.le)).measurable.aemeasurable
    · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hS_nn i ξ) ?_ hq_pos.le)
      exact Finset.sup'_le (hFne i) _ fun A hA ↦
        Finset.le_sup' (f := fun A ↦
            |‖WithLp.toLp 2 (A.mulVec ξ)‖ ^ 2 - Matrix.matrixFrobNorm A ^ 2|)
          (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1)) hA)
    · have hts := tendsto_finset_chaos_sup h𝒜_bdd hf_mem hf_dense ξ
      dsimp only at hts
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hts.rpow_const (Or.inr hq_pos.le))
  have hchaos_lint : ∫⁻ ξ, ENNReal.ofReal (matrixChaosSup 𝒜 ξ ^ q) ∂μ ≤ ENNReal.ofReal (B ^ q) :=
    le_of_tendsto htend (Eventually.of_forall hN_lint)
  have hM_cont : Continuous (fun ξ : Fin n × Fin d₀ → ℝ ↦
      ‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖) := by
    have hmat : Continuous (fun ξ : Fin n × Fin d₀ → ℝ ↦
        uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀) := by
      refine continuous_matrix fun k l ↦ ?_
      simp only [Matrix.sub_apply, uncenteredSampleCov_apply, Matrix.mulVec, dotProduct]
      fun_prop
    exact hmat.norm
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_cont.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le]
  have hle_lint :
      ∫⁻ ξ, ‖‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖‖ₑ ^ q ∂μ ≤
        ∫⁻ ξ, ENNReal.ofReal (matrixChaosSup 𝒜 ξ ^ q) ∂μ := by
    refine lintegral_mono fun ξ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
      (opNorm_sub_le_matrixChaosSup hn hS₀ hS₀_ne ξ) hq_pos.le)
  calc (∫⁻ ξ, ‖‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖‖ₑ ^ q ∂μ) ^
          (1 / q)
      ≤ (∫⁻ ξ, ENNReal.ofReal (matrixChaosSup 𝒜 ξ ^ q) ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hle_lint (by positivity)
    _ ≤ (ENNReal.ofReal (B ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hchaos_lint (by positivity)
    _ = ENNReal.ofReal ((B ^ q) ^ (1 / q)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB_nn q) (by positivity)
    _ = ENNReal.ofReal B := by
        rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

end ChaosReduction

/-! ### 4. Main `L^q` Sample Covariance Theorems -/

section MainTheorems

/-- **Koltchinskii–Lounici $L^q$ sample covariance bound (`thm:CovarianceExpectationBoundLq`)**:
for i.i.d. centered Gaussian vectors $X_1, \dots, X_n \sim \mathcal{N}(0, \Sigma)$ in
$\mathbb{R}^d$ with $n \ge 1$ and $\Sigma \succeq 0$, and for every $q \ge 1$,
$$\|\|\widehat{\Sigma} - \Sigma\|_{\mathrm{op}}\|_q \le C(q) \|\Sigma\|_{\mathrm{op}}
\max\Bigl(\sqrt{\frac{r_2(\Sigma)}{n}}, \frac{r_2(\Sigma)}{n}\Bigr),$$
where $\widehat{\Sigma} = \frac{1}{n}\sum_{i=1}^n X_i X_i^\top$ (`uncenteredSampleCov`),
$r_2(\Sigma)$ is `effectiveDim S`, and $C(q)$ is `gaussianSampleCovLqConst q`. -/
theorem eLpNorm_uncenteredSampleCov_sub_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {S : Matrix d d ℝ}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → d → ℝ}
    (hindep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (X i ω)) P)
    (hX : ∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal
        (gaussianSampleCovLqConst q * ‖S‖ *
          max (Real.sqrt (effectiveDim S / n)) (effectiveDim S / n)) := by
  by_cases hS0 : S = 0
  · subst hS0
    have hXi_ae : ∀ i : Fin n, ∀ᵐ ω ∂P, WithLp.toLp 2 (X i ω) = 0 := fun i ↦ by
      have hmap := (hX i).map_eq
      rw [TauCeti.Probability.multivariateGaussian_zero_right] at hmap
      have hnull :
          P ((fun ω ↦ WithLp.toLp 2 (X i ω)) ⁻¹' ({(0 : EuclideanSpace ℝ d)}ᶜ)) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable (hX i).aemeasurable
          (measurableSet_singleton _).compl, hmap]
        simp
      exact ae_iff.mpr hnull
    have hae : ∀ᵐ ω ∂P, ‖uncenteredSampleCov (fun i ↦ X i ω) - (0 : Matrix d d ℝ)‖ = 0 := by
      filter_upwards [ae_all_iff.mpr hXi_ae] with ω hω
      have hcov : uncenteredSampleCov (fun i ↦ X i ω) = 0 := by
        ext r s
        have hXr (i : Fin n) : X i ω r = 0 := by
          have := congrArg (fun v : EuclideanSpace ℝ d ↦ v r) (hω i)
          simpa using this
        simp [uncenteredSampleCov_apply, hXr]
      simp [hcov]
    rw [eLpNorm_congr_ae hae]
    simp
  set d₀ : ℕ := Fintype.card d
  let e : d ≃ Fin d₀ := Fintype.equivFin d
  let S₀ : Matrix (Fin d₀) (Fin d₀) ℝ := S.submatrix e.symm e.symm
  have hS₀ : S₀.PosSemidef := hS.submatrix e.symm
  have hS₀_ne : S₀ ≠ 0 := by
    intro h0
    apply hS0
    ext i j
    have hij := congrFun (congrFun h0 (e i)) (e j)
    simpa [S₀, Equiv.symm_apply_apply] using hij
  let proj : EuclideanSpace ℝ d → EuclideanSpace ℝ (Fin d₀) :=
    fun x ↦ WithLp.toLp 2 (fun r ↦ x (e.symm r))
  have hproj_meas : Measurable proj := by fun_prop
  let X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d₀) := fun i ω ↦ proj (WithLp.toLp 2 (X i ω))
  have hX₀_indep : iIndepFun (fun i ω ↦ X₀ i ω) P :=
    hindep.comp (fun _ ↦ proj) (fun _ ↦ hproj_meas)
  have hX₀_law : ∀ i, P.map (X₀ i) = multivariateGaussian 0 S₀ := fun i ↦ by
    have hcomp : X₀ i = proj ∘ (fun ω ↦ WithLp.toLp 2 (X i ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable (hX i).aemeasurable,
      (hX i).map_eq]
    have h0 : (WithLp.toLp 2 fun _ : Fin d₀ ↦ (0 : ℝ)) = 0 := by ext; simp
    simpa [proj, S₀, h0] using TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ d) hS e.symm
  have hP_map : P.map (fun ω i ↦ X₀ i ω) =
      Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₀ := by
    have hae_meas : ∀ i : Fin n, AEMeasurable (X₀ i) P :=
      fun i ↦ hproj_meas.comp_aemeasurable (hX i).aemeasurable
    rw [hX₀_indep.map_fun_eq_pi_map hae_meas]
    simp_rw [hX₀_law]
  let U : Matrix (Fin d₀) (Fin d₀) ℝ :=
    (hS₀.isHermitian.eigenvectorUnitary : Matrix (Fin d₀) (Fin d₀) ℝ)
  let lam : Fin d₀ → ℝ := hS₀.isHermitian.eigenvalues
  let L : Matrix (Fin d₀) (Fin d₀) ℝ := U * Matrix.diagonal (fun r ↦ Real.sqrt (lam r))
  have hLL : L * Lᵀ = S₀ := by
    have hS₀_spec : S₀ = U * Matrix.diagonal lam * Uᵀ := by
      have h := hS₀.isHermitian.spectral_theorem
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using h
    calc L * Lᵀ = U * (Matrix.diagonal (fun r ↦ Real.sqrt (lam r)) *
            Matrix.diagonal (fun r ↦ Real.sqrt (lam r))) * Uᵀ := by
          dsimp [L]
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc (Matrix.diagonal _), ← Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by
          have hd :
              (Matrix.diagonal fun r ↦ Real.sqrt (lam r)) *
                  (Matrix.diagonal fun r ↦ Real.sqrt (lam r)) =
                Matrix.diagonal lam := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1
            ext r
            exact Real.mul_self_sqrt (hS₀.eigenvalues_nonneg r)
          rw [hd]
      _ = S₀ := hS₀_spec.symm
  let Φ : (Fin n × Fin d₀ → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d₀)) :=
    fun ξ i ↦ L.toEuclideanLin (WithLp.toLp 2 (fun r ↦ ξ (i, r)))
  let μ : Measure (Fin n × Fin d₀ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hμ_map : μ.map Φ = Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₀ :=
    pi_gaussianReal_prod_map_linear n d₀ L hLL
  let g : (Fin n → EuclideanSpace ℝ (Fin d₀)) → ℝ :=
    fun y ↦ ‖uncenteredSampleCov (fun i r ↦ y i r) - S₀‖
  have hg_cont : Continuous g := by
    refine Continuous.norm (continuous_matrix fun r s ↦ ?_)
    simp only [Matrix.sub_apply, uncenteredSampleCov_apply]
    fun_prop
  have hnorm_eq : ∀ ω, ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖ = g (fun i ↦ X₀ i ω) := by
    intro ω
    have hsub : (uncenteredSampleCov (fun i ↦ X i ω) - S).submatrix e.symm e.symm =
        uncenteredSampleCov (fun i r ↦ X₀ i ω r) - S₀ := by
      ext r s
      simp [S₀, uncenteredSampleCov_apply, X₀, proj]
    rw [← l2_opNorm_submatrix_equiv e (uncenteredSampleCov (fun i ↦ X i ω) - S), hsub]
  have hcomp_Φ : ∀ ξ, g (Φ ξ) =
      ‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖ := fun ξ ↦ by
    rfl
  have hX₀_aem : AEMeasurable (fun ω i ↦ X₀ i ω) P :=
    AEMeasurable.of_eval fun i ↦ hproj_meas.comp_aemeasurable (hX i).aemeasurable
  have hΦ_meas : Measurable Φ := by fun_prop
  calc eLpNorm (fun ω ↦ ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖) (ENNReal.ofReal q) P
      = eLpNorm (g ∘ fun ω i ↦ X₀ i ω) (ENNReal.ofReal q) P := by
        congr 1; ext ω; exact hnorm_eq ω
    _ = eLpNorm g (ENNReal.ofReal q) (P.map fun ω i ↦ X₀ i ω) :=
        (eLpNorm_map_measure hg_cont.aestronglyMeasurable hX₀_aem).symm
    _ = eLpNorm g (ENNReal.ofReal q) (μ.map Φ) := by rw [hP_map, hμ_map]
    _ = eLpNorm (g ∘ Φ) (ENNReal.ofReal q) μ :=
        eLpNorm_map_measure hg_cont.aestronglyMeasurable hΦ_meas.aemeasurable
    _ = eLpNorm (fun ξ ↦ ‖uncenteredSampleCov (fun i k ↦ L.mulVec (fun r ↦ ξ (i, r)) k) - S₀‖)
          (ENNReal.ofReal q) μ := by
        refine eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ hcomp_Φ ξ)
    _ ≤ ENNReal.ofReal
          (gaussianSampleCovLqConst q * ‖S₀‖ *
            max (Real.sqrt (effectiveDim S₀ / n)) (effectiveDim S₀ / n)) :=
        canonical_eLpNorm_uncenteredSampleCov_sub_le hn hS₀ hS₀_ne hq
    _ = ENNReal.ofReal
          (gaussianSampleCovLqConst q * ‖S‖ *
            max (Real.sqrt (effectiveDim S / n)) (effectiveDim S / n)) := by
        rw [l2_opNorm_submatrix_equiv e S, effectiveDim_submatrix_equiv e S]

/-- `MemLp` membership for `ω ↦ uncenteredSampleCov (fun i ↦ X i ω) - S` under `L^q`
(`q ≥ 1`). -/
theorem memLp_uncenteredSampleCov_sub {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {S : Matrix d d ℝ}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → d → ℝ}
    (hindep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (X i ω)) P)
    (hX : ∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ uncenteredSampleCov (fun i ↦ X i ω) - S) (ENNReal.ofReal q) P := by
  have hX_aem : ∀ i : Fin n, AEMeasurable (fun ω ↦ X i ω) P := fun i ↦
    (WithLp.measurable_ofLp 2 (d → ℝ)).comp_aemeasurable (hX i).aemeasurable
  have hmat_aem : AEMeasurable (fun ω ↦ uncenteredSampleCov (fun i ↦ X i ω) - S) P := by
    have hcont : Continuous (fun y : Fin n → d → ℝ ↦ uncenteredSampleCov y - S) := by
      refine continuous_matrix fun r s ↦ ?_
      simp only [Matrix.sub_apply, uncenteredSampleCov_apply]
      fun_prop
    exact hcont.measurable.comp_aemeasurable (AEMeasurable.of_eval hX_aem)
  rw [MemLp, ← eLpNorm_norm _ hmat_aem.aestronglyMeasurable]
  exact (eLpNorm_uncenteredSampleCov_sub_le hn hindep hX hS hq).trans_lt ENNReal.ofReal_lt_top

/-- Integrability of `‖uncenteredSampleCov (fun i ↦ X i ω) - S‖ ^ q` under `P` for `q ≥ 1`. -/
theorem integrable_rpow_norm_uncenteredSampleCov_sub {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {S : Matrix d d ℝ}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → d → ℝ}
    (hindep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (X i ω)) P)
    (hX : ∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun ω ↦ ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖ ^ q) P := by
  have hmem := memLp_uncenteredSampleCov_sub hn hindep hX hS hq
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
    hmem.integrable_norm_rpow hq0 hq_top

/-- Bochner-integral $L^q$ form of Koltchinskii–Lounici (`thm:CovarianceExpectationBoundLq`):
for `q ≥ 1`, `(𝔼[‖\widehat{\Sigma} - \Sigma‖^q])^{1/q} \le C(q) \|\Sigma\|_{\mathrm{op}}
\max(\sqrt{r_2(\Sigma)/n}, r_2(\Sigma)/n)`. -/
theorem integral_rpow_norm_uncenteredSampleCov_sub_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {S : Matrix d d ℝ}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → d → ℝ}
    (hindep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (X i ω)) P)
    (hX : ∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖ ^ q ∂P) ^ (1 / q) ≤
      gaussianSampleCovLqConst q * ‖S‖ *
        max (Real.sqrt (effectiveDim S / n)) (effectiveDim S / n) := by
  have hq_pos : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint := integrable_rpow_norm_uncenteredSampleCov_sub hn hindep hX hS hq
  have hbound := eLpNorm_uncenteredSampleCov_sub_le hn hindep hX hS hq
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖) P :=
    (memLp_uncenteredSampleCov_sub hn hindep hX hS hq).aestronglyMeasurable.norm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas,
    ENNReal.toReal_ofReal hq_pos.le] at hbound
  have hlint : ∫⁻ ω, ‖‖uncenteredSampleCov (fun i ↦ X i ω) - S‖‖ₑ ^ q ∂P =
      ENNReal.ofReal (∫ ω, ‖uncenteredSampleCov (fun i ↦ X i ω) - S‖ ^ q ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q) (by positivity)] at hbound
  have hrhs_nn : 0 ≤ gaussianSampleCovLqConst q * ‖S‖ *
      max (Real.sqrt (effectiveDim S / n)) (effectiveDim S / n) := by
    have hconst := (gaussianSampleCovLqConst_pos hq).le
    have hnorm := norm_nonneg S
    have hmax : 0 ≤ max (Real.sqrt (effectiveDim S / n)) (effectiveDim S / n) :=
      le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hbound

end MainTheorems

end Papers.arxiv_2308_08751
