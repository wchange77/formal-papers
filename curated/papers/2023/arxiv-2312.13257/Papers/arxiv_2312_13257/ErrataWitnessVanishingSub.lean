module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Defs
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.LossWitnesses

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Statistics.HighDimensional.MEstimator.Differentiability
import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Papers.arxiv_2312_13257.SmoothedConsistencySub
import Papers.arxiv_2312_13257.SmoothedConvergenceSub
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Vanishing Smooth Noise Discrepancy Helpers (`\eqref{concl_vanishing_noise}`)

Supporting scaled Gaussian potentials, interior Huber KKT/trace identities, Wishart smallest-
eigenvalue bounds, and Gaussian matrix operator-norm tails for `ErrataWitnessVanishing.lean`.

## Main declarations

- `Papers.arxiv_2312_13257.scaledGaussianPotential`: smooth log-density potential
  `stdGaussianRealPotential (x / s) + Real.log s` of `N(0, s^2)`.
- `Papers.arxiv_2312_13257.measurePreserving_jointReduction`: measure-preserving coupling from
  standard Gaussian variables to the `Dirac 0` + scaled smooth potential product measure.
- `Papers.arxiv_2312_13257.minNormMEstimator_huber_eq_and_trace`,
  `Papers.arxiv_2312_13257.ridgeMEstimator_huber_eq_and_trace`: exact interior Huber M-estimator
  formulas and Jacobian traces.
- `Papers.arxiv_2312_13257.prob_opNorm_stdGaussianMatrix_gt_le`,
  `Papers.arxiv_2312_13257.prob_wishartMinEigenvalue_lt_le`: non-asymptotic spectral tails.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2312.13257`): lines 1619–1644.
See `Papers/arxiv_2312_13257/ErrataWitnessVanishing.lean` for the main counterexample theorem and
`Papers/arxiv_2312_13257/SmoothedVanishing.lean` (`lemma_vanishing_moment_bound`) for the
repaired bound.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Scaled Gaussian Potential and Measure-Preserving Reduction -/

section ScaledGaussianPotential

/-- Scaled Gaussian log-density potential `φ_s(x) = φ₀(x / s) + log s` corresponding to `N(0, s²)`
(for `s > 0`, equal to `x² / (2 s²) + log(2π s²) / 2`). -/
@[expose] def scaledGaussianPotential (s x : ℝ) : ℝ :=
  stdGaussianRealPotential (x / s) + Real.log s

theorem scaledGaussianPotential_def (s x : ℝ) :
    scaledGaussianPotential s x = stdGaussianRealPotential (x / s) + Real.log s := rfl

/-- `scaledGaussianPotential s` is `C^k` smooth (in particular `C²`) for every `s : ℝ`. -/
theorem contDiff_scaledGaussianPotential (s : ℝ) {k : ℕ∞} :
    ContDiff ℝ k (scaledGaussianPotential s) := by
  rw [show scaledGaussianPotential s =
      fun x ↦ stdGaussianRealPotential (x / s) + Real.log s from
    funext (scaledGaussianPotential_def s)]
  exact (contDiff_stdGaussianRealPotential.comp (contDiff_id.div_const s)).add contDiff_const

/-- Exact first derivative `deriv (scaledGaussianPotential s) x = x / s ^ 2` for `s ≠ 0`. -/
theorem deriv_scaledGaussianPotential {s : ℝ} (_hs : s ≠ 0) (x : ℝ) :
    deriv (scaledGaussianPotential s) x = x / s ^ 2 := by
  have h1 : HasDerivAt stdGaussianRealPotential (x / s) (x / s) := by
    have hd := ((contDiff_stdGaussianRealPotential (k := 2)).differentiable
      (by norm_num) (x / s)).hasDerivAt
    simpa [deriv_stdGaussianRealPotential] using hd
  have h3 := (h1.comp x (by simpa using (hasDerivAt_id x).div_const s)).add_const (Real.log s)
  rw [show (fun x ↦ (stdGaussianRealPotential ∘ fun u ↦ u / s) x + Real.log s) =
      scaledGaussianPotential s from funext fun u ↦ (scaledGaussianPotential_def s u).symm] at h3
  rw [h3.deriv, div_eq_mul_inv, sq]; ring

/-- Uniform second-derivative bound `|deriv (deriv (scaledGaussianPotential s)) x| ≤ s ^ (-2)`
for `0 < s`. -/
theorem abs_deriv_deriv_scaledGaussianPotential_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |deriv (deriv (scaledGaussianPotential s)) x| ≤ s ^ (-2 : ℝ) := by
  have hfn : deriv (scaledGaussianPotential s) = fun u : ℝ ↦ u / s ^ 2 :=
    funext (deriv_scaledGaussianPotential hs.ne')
  have hd : HasDerivAt (fun u : ℝ ↦ u / s ^ 2) (s ^ 2)⁻¹ x := by
    simpa using (hasDerivAt_id x).div_const (s ^ 2)
  rw [hfn, hd.deriv, show (s ^ 2)⁻¹ = s ^ (-2 : ℝ) by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le]; norm_num]
  exact le_of_eq (abs_of_pos (Real.rpow_pos_of_pos hs (-2 : ℝ)))

/-- Identification `logDensityMeasure (scaledGaussianPotential s) = gaussianReal 0 s²` for `0 < s`.
-/
theorem logDensityMeasure_scaledGaussianPotential {s : ℝ} (hs : 0 < s) :
    logDensityMeasure (scaledGaussianPotential s) = gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩ := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := by rw [ne_eq, ← NNReal.coe_eq_zero]; exact pow_ne_zero 2 hs.ne'
  rw [logDensityMeasure_def, gaussianReal_of_var_ne_zero 0 hv]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gaussianPDF, gaussianPDFReal]; congr 1
  rw [scaledGaussianPotential_def, stdGaussianRealPotential_def]
  have h2pi_pos : 0 < 2 * π := by positivity
  have hlog : Real.exp (-(Real.log (2 * π) / 2)) = (Real.sqrt (2 * π))⁻¹ := by
    rw [← Real.log_sqrt h2pi_pos.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr h2pi_pos)]
  have hsqrt_v : Real.sqrt (2 * π * (v : ℝ)) = Real.sqrt (2 * π) * s := by
    change Real.sqrt (2 * π * s ^ 2) = Real.sqrt (2 * π) * s
    rw [Real.sqrt_mul h2pi_pos.le, Real.sqrt_sq hs.le]
  calc Real.exp (-((x / s) ^ 2 / 2 + Real.log (2 * π) / 2 + Real.log s))
      = Real.exp (-(Real.log (2 * π) / 2)) * Real.exp (-Real.log s) *
          Real.exp (-((x / s) ^ 2 / 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = (Real.sqrt (2 * π))⁻¹ * s⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) := by
        rw [hlog, Real.exp_neg, Real.exp_log hs]
        congr 2; change -((x / s) ^ 2 / 2) = -(x - 0) ^ 2 / (2 * s ^ 2); ring
    _ = (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) := by
        rw [hsqrt_v, mul_inv]

/-- `logDensityMeasure (scaledGaussianPotential s)` is a probability measure whenever `0 < s`. -/
theorem isProbabilityMeasure_logDensityMeasure_scaledGaussianPotential {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (logDensityMeasure (scaledGaussianPotential s)) := by
  rw [logDensityMeasure_scaledGaussianPotential hs]
  exact instIsProbabilityMeasureGaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩

private lemma measurePreserving_scale_gaussianReal {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (fun y : ℝ ↦ s * y) (gaussianReal 0 1)
      (logDensityMeasure (scaledGaussianPotential s)) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [logDensityMeasure_scaledGaussianPotential hs, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1

private lemma measurePreserving_pi_scale_gaussianReal (n : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (fun (u : Fin n → ℝ) (i : Fin n) ↦ s * u i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (prodLogDensityMeasure n (scaledGaussianPotential s)) := by
  have hprob := isProbabilityMeasure_logDensityMeasure_scaledGaussianPotential hs
  have hm : Measurable (fun (u : Fin n → ℝ) (i : Fin n) ↦ s * u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  refine ⟨hm, ?_⟩; rw [prodLogDensityMeasure_def]; refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), show (fun (u : Fin n → ℝ) (i : Fin n) ↦
    s * u i) ⁻¹' Set.univ.pi t = Set.univ.pi (fun i ↦ (s * ·) ⁻¹' t i) by ext u; simp [Set.mem_pi],
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← (measurePreserving_scale_gaussianReal hs).map_eq]
  exact (Measure.map_apply (measurable_const.mul measurable_id) (ht i)).symm

private lemma pi_dirac_zero (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) = Measure.dirac (0 : Fin n → ℝ) := by
  refine Measure.pi_eq fun s hs ↦ ?_; rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h0 : ∀ i : Fin n, (0 : ℝ) ∈ s i
  · rw [Set.indicator_of_mem (fun i _ ↦ h0 i), Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i), Pi.one_apply]).symm
  · push Not at h0; obtain ⟨i₀, hi₀⟩ := h0
    rw [Set.indicator_of_notMem (fun hmem ↦ hi₀ (Set.mem_pi.mp hmem i₀ (mem_univ i₀)))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀])).symm

/-- Measure-preserving reduction from `(G, u) ~ stdGaussian × N(0, 1)^n` to
`(G, (0, s • u))` under `(Dirac 0)^n × (N(0, s²))^n`. -/
theorem measurePreserving_jointReduction (n p : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (fun gu : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ) ↦
        (gu.1, ((0 : Fin n → ℝ), fun i : Fin n ↦ s * gu.2 i)))
      ((TauCeti.Probability.stdGaussianMatrix n p).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      ((TauCeti.Probability.stdGaussianMatrix n p).prod
        ((Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)).prod
          (prodLogDensityMeasure n (scaledGaussianPotential s)))) := by
  have hprob := isProbabilityMeasure_logDensityMeasure_scaledGaussianPotential hs
  have hdirac_prod : MeasurePreserving (fun z : Fin n → ℝ ↦ ((0 : Fin n → ℝ), z))
      (prodLogDensityMeasure n (scaledGaussianPotential s))
      ((Measure.pi fun _ : Fin n ↦ Measure.dirac (0 : ℝ)).prod
        (prodLogDensityMeasure n (scaledGaussianPotential s))) := by
    have hm0 : Measurable (fun z : Fin n → ℝ ↦ ((0 : Fin n → ℝ), z)) :=
      measurable_const.prodMk measurable_id
    refine ⟨hm0, ?_⟩; rw [pi_dirac_zero n]; refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hm0 (hA.prod hB), Measure.dirac_apply' _ hA]
    by_cases hz : (0 : Fin n → ℝ) ∈ A
    · rw [show (fun z : Fin n → ℝ ↦ ((0 : Fin n → ℝ), z)) ⁻¹' (A ×ˢ B) = B by ext z; simp [hz],
        Set.indicator_of_mem hz, Pi.one_apply, one_mul]
    · rw [show (fun z : Fin n → ℝ ↦ ((0 : Fin n → ℝ), z)) ⁻¹' (A ×ˢ B) = ∅ by ext z; simp [hz],
        measure_empty, Set.indicator_of_notMem hz, zero_mul]
  exact (MeasurePreserving.id _).prod
    (hdirac_prod.comp (measurePreserving_pi_scale_gaussianReal n hs))

end ScaledGaussianPotential

/-! ### 2. Deterministic Linear Algebra and Huber Interior Optimality -/

section LinearAlgebraAndKKT

private lemma dotProduct_gram_eq_norm_sq {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin p → ℝ) : x ⬝ᵥ (Gᵀ * G) *ᵥ x = ‖G.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have h1 : x ⬝ᵥ (Gᵀ * G) *ᵥ x = ⟪v, (Gᵀ * G).toEuclideanLin v⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hmul : (Gᵀ * G).toEuclideanLin v = Gᵀ.toEuclideanLin (G.toEuclideanLin v) := by
    ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hconj : Gᵀ = Gᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h1, hmul, hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Singular-value lower bound `κ ‖v‖ ≤ ‖G v‖` (`0 < κ`) implies `(Gᵀ * G).PosDef`. -/
theorem posDef_gram_of_norm_ge {n p : ℕ} {G : Matrix (Fin n) (Fin p) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hG_low : ∀ v : EuclideanSpace ℝ (Fin p), κ * ‖v‖ ≤ ‖G.toEuclideanLin v‖) :
    (Gᵀ * G).PosDef := by
  have hsym : (Gᵀ * G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun hv0 ↦ hx (by
    ext j
    simpa [v] using congrFun (congrArg WithLp.ofLp hv0) j)
  have hGv_pos : 0 < ‖G.toEuclideanLin v‖ :=
    lt_of_lt_of_le (mul_pos hκ (norm_pos_iff.mpr hv)) (hG_low v)
  simpa [star_trivial, dotProduct_gram_eq_norm_sq, v] using sq_pos_of_pos hGv_pos

/-- Adding `c • 1` (`c ≥ 0`) preserves positive definiteness of `Gᵀ * G`. -/
theorem posDef_gram_add_nonneg_smul {n p : ℕ} {G : Matrix (Fin n) (Fin p) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hG0 : (Gᵀ * G).PosDef) :
    (Gᵀ * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have hsym : (Gᵀ * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hsym, fun x hx ↦ ?_⟩
  have h1 : 0 < star x ⬝ᵥ (Gᵀ * G) *ᵥ x := (Matrix.posDef_iff_dotProduct_mulVec.mp hG0).2 hx
  have h2 : 0 ≤ c * (star x ⬝ᵥ x) :=
    mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ by simpa [star_trivial] using mul_self_nonneg (x j))
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]; linarith

/-- For positive-definite `M`, every diagonal entry satisfies `0 < M⁻¹ j j` and
`1 ≤ M j j * M⁻¹ j j`. -/
theorem diag_mul_inv_ge_one_of_posDef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) (j : Fin p) : 0 < M⁻¹ j j ∧ 1 ≤ M j j * M⁻¹ j j := by
  let e : Fin p → ℝ := Pi.single j 1
  let w : Fin p → ℝ := M⁻¹ *ᵥ e
  have hMw : M *ᵥ w = e := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h0 : M *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
    rw [hMw] at h0; simpa [e] using congrFun h0 j
  have hM_sym : Mᵀ = M := by
    have hh := hM.1.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hw_quad : w ⬝ᵥ (M *ᵥ w) = M⁻¹ j j := by
    rw [hMw]; simp [w, e, dotProduct_single, Matrix.mulVec_single]
  have hMii_pos : 0 < M⁻¹ j j := by
    rw [← hw_quad]; simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hw_ne
  refine ⟨hMii_pos, ?_⟩
  let t : ℝ := (M⁻¹ j j)⁻¹
  have hz_nn : 0 ≤ (e - t • w) ⬝ᵥ (M *ᵥ (e - t • w)) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (e - t • w)
  have heMe : e ⬝ᵥ (M *ᵥ e) = M j j := by simp [e, single_dotProduct, Matrix.mulVec_single]
  have hwMe : w ⬝ᵥ (M *ᵥ e) = 1 := by
    rw [Matrix.dotProduct_mulVec, show w ᵥ* M = Mᵀ *ᵥ w from (Matrix.mulVec_transpose M w).symm,
      hM_sym, hMw]; simp [e, dotProduct_single]
  have heMw : e ⬝ᵥ (M *ᵥ w) = 1 := by rw [hMw]; simp [e]
  have hz_exp : (e - t • w) ⬝ᵥ (M *ᵥ (e - t • w)) =
      e ⬝ᵥ (M *ᵥ e) - t * (w ⬝ᵥ (M *ᵥ e)) - t * (e ⬝ᵥ (M *ᵥ w)) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]; simp [smul_eq_mul]; ring
  rw [hz_exp, heMe, hwMe, heMw, hw_quad, show t ^ 2 * M⁻¹ j j = t by
    dsimp [t]; rw [sq, mul_assoc, inv_mul_cancel₀ hMii_pos.ne', mul_one]] at hz_nn
  have ht_le : (M⁻¹ j j)⁻¹ ≤ M j j := by dsimp [t] at hz_nn; linarith
  calc (1 : ℝ) = (M⁻¹ j j)⁻¹ * M⁻¹ j j := (inv_mul_cancel₀ hMii_pos.ne').symm
    _ ≤ M j j * M⁻¹ j j := mul_le_mul_of_nonneg_right ht_le hMii_pos.le

/-- Residual coordinate `(ε - G (Gᵀ G + c I)⁻¹ Gᵀ ε) i` as a unit-ball inner product `⟪v, ε⟫_ℝ`
with `‖v‖² ≤ 1`. -/
theorem resid_eq_inner_of_gram_add_smul {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin p) (Fin p) ℝ}
    (hM_eq : M = Gᵀ * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)) (hM : M.PosDef) (i : Fin n) :
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let w : EuclideanSpace ℝ (Fin p) := M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin e)
    let v : EuclideanSpace ℝ (Fin n) := e - G.toEuclideanLin w
    (∀ ε : EuclideanSpace ℝ (Fin n),
        (ε - G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))) i = ⟪v, ε⟫_ℝ) ∧
      ‖v‖ ^ 2 ≤ 1 := by
  intro e w v
  have hM_sym : Mᵀ = M := by
    have hh := hM.1.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hMinv_sym : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_sym]
  have hMw : M.toEuclideanLin w = Gᵀ.toEuclideanLin e := by
    dsimp [w]; rw [← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM.det_pos.ne' _
  have inner_adj : ∀ {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
      (x : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin k)),
      ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := fun A x y ↦ by
    have hconj : Aᵀ = Aᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  refine ⟨fun ε ↦ ?_, ?_⟩
  · have hterm : ⟪e, G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))⟫_ℝ =
        ⟪G.toEuclideanLin w, ε⟫_ℝ := by
      calc ⟪e, G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))⟫_ℝ
          = ⟪Gᵀ.toEuclideanLin e, M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε)⟫_ℝ := inner_adj G _ _
        _ = ⟪M⁻¹ᵀ.toEuclideanLin (Gᵀ.toEuclideanLin e), Gᵀ.toEuclideanLin ε⟫_ℝ := inner_adj M⁻¹ _ _
        _ = ⟪w, Gᵀ.toEuclideanLin ε⟫_ℝ := by rw [hMinv_sym]
        _ = ⟪G.toEuclideanLin w, ε⟫_ℝ := by rw [real_inner_comm, ← inner_adj G ε w, real_inner_comm]
    rw [show (ε - G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))) i =
        ⟪e, ε - G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))⟫_ℝ by
      dsimp [e]; rw [EuclideanSpace.inner_single_left]; simp, inner_sub_right, hterm,
        ← inner_sub_left]
  · have hM_quad : ⟪w, M.toEuclideanLin w⟫_ℝ = ‖G.toEuclideanLin w‖ ^ 2 + c * ‖w‖ ^ 2 := by
      have hlin : M.toEuclideanLin w = Gᵀ.toEuclideanLin (G.toEuclideanLin w) + c • w := by
        rw [hM_eq]; ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have h1 : ⟪w, Gᵀ.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ = ‖G.toEuclideanLin w‖ ^ 2 := by
        rw [real_inner_comm, ← inner_adj G (G.toEuclideanLin w) w, real_inner_self_eq_norm_sq]
      rw [hlin, inner_add_right, h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have heGw : ⟪e, G.toEuclideanLin w⟫_ℝ = ‖G.toEuclideanLin w‖ ^ 2 + c * ‖w‖ ^ 2 := by
      rw [inner_adj G e w, ← hMw, real_inner_comm, hM_quad]
    have hv_sq : ‖v‖ ^ 2 = ‖e‖ ^ 2 - 2 * ⟪e, G.toEuclideanLin w⟫_ℝ + ‖G.toEuclideanLin w‖ ^ 2 := by
      dsimp [v]; rw [norm_sub_sq_real]
    rw [hv_sq, show ‖e‖ ^ 2 = 1 by simp [e], heGw]
    nlinarith [sq_nonneg ‖G.toEuclideanLin w‖, mul_nonneg hc (sq_nonneg ‖w‖)]

private lemma huberDeriv_one_eq_iff_of_abs_lt_one {x y : ℝ} (hy : |y| < 1)
    (hxy : deriv (scalarHuberLoss 1) x = y) : x = y := by
  rw [deriv_scalarHuberLoss zero_le_one] at hxy
  rcases le_or_gt |x| 1 with hx | hx
  · rwa [scalarHuberDeriv_of_abs_le hx] at hxy
  · rcases lt_or_gt_of_ne (show x ≠ 0 by intro rfl; norm_num at hx) with hxneg | hxpos
    · have hle : x ≤ -1 := by rw [abs_of_neg hxneg] at hx; linarith
      rw [scalarHuberDeriv_of_le_neg zero_le_one hle] at hxy; rw [← hxy] at hy; norm_num at hy
    · have hle : 1 ≤ x := by rw [abs_of_pos hxpos] at hx; linarith
      rw [scalarHuberDeriv_of_le zero_le_one hle] at hxy; rw [← hxy] at hy; norm_num at hy

private lemma isMinOn_ridgeMEstimatorObj_of_kkt {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ) {μ : ℝ} (_hμ : 0 ≤ μ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)} {h₀ : EuclideanSpace ℝ (Fin p)}
    (hkkt : Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h₀)) = ((n : ℝ) * μ) • h₀) :
    IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h₀ := by
  intro h _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htang : ∀ i : Fin n, ρ (ε i - (G.toEuclideanLin h₀) i) +
      deriv ρ (ε i - (G.toEuclideanLin h₀) i) * ((G.toEuclideanLin (h₀ - h)) i) ≤
      ρ (ε i - (G.toEuclideanLin h) i) := fun i ↦ by
    let a := ε i - (G.toEuclideanLin h₀) i
    let b := ε i - (G.toEuclideanLin h) i
    rw [← show b - a = (G.toEuclideanLin (h₀ - h)) i by simp [a, b, map_sub]]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hsl := hconv.deriv_le_slope (mem_univ a) (mem_univ b) hlt (hdiff a)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
    · have hab : b - a = 0 := sub_eq_zero.mpr heq.symm
      have heq' : ε i - (G.toEuclideanLin h₀) i = ε i - (G.toEuclideanLin h) i := heq
      rw [hab, mul_zero, add_zero, heq']
    · have hsl := hconv.slope_le_deriv (mem_univ b) (mem_univ a) hgt (hdiff a)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htang i
  rw [Finset.sum_add_distrib] at hsum
  have hconj : Gᵀ = Gᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hlin_term : ∑ i : Fin n,
      deriv ρ (ε i - (G.toEuclideanLin h₀) i) * (G.toEuclideanLin (h₀ - h)) i =
      ((n : ℝ) * μ) * ⟪h₀, h₀ - h⟫_ℝ := by
    have h1 : ∑ i : Fin n,
        deriv ρ (ε i - (G.toEuclideanLin h₀) i) * (G.toEuclideanLin (h₀ - h)) i =
        ⟪vecMap (deriv ρ) (ε - G.toEuclideanLin h₀), G.toEuclideanLin (h₀ - h)⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← hconj, hkkt, real_inner_smul_left]
  have hridge_term : (μ / 2) * ‖h₀‖ ^ 2 - μ * ⟪h₀, h₀ - h⟫_ℝ ≤ (μ / 2) * ‖h‖ ^ 2 := by
    have hid : (μ / 2) * ‖h‖ ^ 2 - ((μ / 2) * ‖h₀‖ ^ 2 - μ * ⟪h₀, h₀ - h⟫_ℝ) =
        (μ / 2) * ‖h - h₀‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm h₀ h]; ring
    linarith [show 0 ≤ (μ / 2) * ‖h - h₀‖ ^ 2 by positivity]
  dsimp only [Set.mem_ofPred_eq]
  rw [ridgeMEstimatorObj_def, ridgeMEstimatorObj_def, mEstimatorObj_def, mEstimatorObj_def]
  have hsum_div : (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h₀) i) +
      μ * ⟪h₀, h₀ - h⟫_ℝ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) := by
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [mul_add, hlin_term, show (1 / (n : ℝ)) * (((n : ℝ) * μ) * ⟪h₀, h₀ - h⟫_ℝ) =
      μ * ⟪h₀, h₀ - h⟫_ℝ by field_simp [hn_pos.ne']] at hm; exact hm
  linarith

private lemma jacobianTrace_sub_linear {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) (hres : ∀ i : Fin n,
      |(ε - G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))) i| < 1)
    (hf : ∀ ε' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, |(ε' - G.toEuclideanLin (M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε'))) i| < 1) →
      f ε' = M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε')) :
    jacobianTrace (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1))
      (ε' - G.toEuclideanLin (f ε'))) ε = (n : ℝ) - (G * M⁻¹ * Gᵀ).trace := by
  let hLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun ε' ↦ M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε')
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - G * M⁻¹ * Gᵀ
  let resLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ε' ↦ A.toEuclideanLin ε'
  have hres_eq : ∀ ε', resLin ε' = ε' - G.toEuclideanLin (hLin ε') := fun ε' ↦ by
    dsimp [resLin, A, hLin]; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, {ε' : EuclideanSpace ℝ (Fin n) | |resLin ε' i| < 1}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap).continuous.abs
    continuous_const
  have hev : (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1)) (ε' - G.toEuclideanLin (f ε'))) =ᶠ[𝓝 ε]
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
    filter_upwards [hU_open.mem_nhds (mem_iInter.mpr fun i ↦ by
      rw [mem_ofPred_eq, hres_eq]; exact hres i)] with ε' hε'
    have hε'_i : ∀ i : Fin n, |(ε' - G.toEuclideanLin (hLin ε')) i| < 1 := fun i ↦ by
      rw [← hres_eq]; exact mem_iInter.mp hε' i
    rw [hf ε' hε'_i]; ext i
    rw [vecMap_apply, deriv_scalarHuberLoss zero_le_one,
      scalarHuberDeriv_of_abs_le (hε'_i i).le, Matrix.toEuclideanCLM_apply, ← hres_eq]
  rw [jacobianTrace_eq_matrix_trace
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.congr_of_eventuallyEq hev).fderiv)]
  dsimp [A]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]

/-- Exact OLS formula and Jacobian trace `n - p` for `minNormMEstimator (scalarHuberLoss 1)` when
all residual coordinates lie strictly inside `(-1, 1)`. -/
theorem minNormMEstimator_huber_eq_and_trace {n p : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin p) ℝ} (hM₀ : (Gᵀ * G).PosDef)
    {ε : EuclideanSpace ℝ (Fin n)}
    (hres : ∀ i : Fin n,
      |(ε - G.toEuclideanLin ((Gᵀ * G)⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))) i| < 1) :
    minNormMEstimator (scalarHuberLoss 1) G ε =
        (Gᵀ * G)⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε) ∧
      jacobianTrace (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1))
          (ε' - G.toEuclideanLin (minNormMEstimator (scalarHuberLoss 1) G ε'))) ε =
        (n : ℝ) - (p : ℝ) := by
  let M₀ : Matrix (Fin p) (Fin p) ℝ := Gᵀ * G
  let hLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun ε' ↦ M₀⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε')
  have hpt : ∀ ε' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, |(ε' - G.toEuclideanLin (hLin ε')) i| < 1) →
      minNormMEstimator (scalarHuberLoss 1) G ε' = hLin ε' := by
    intro ε' hε'
    let h_star := hLin ε'
    let h₀ := minNormMEstimator (scalarHuberLoss 1) G ε'
    have hM₀_h : M₀.toEuclideanLin h_star = Gᵀ.toEuclideanLin ε' := by
      dsimp [h_star, hLin]; rw [← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM₀.det_pos.ne' _
    have hvec_id : vecMap (deriv (scalarHuberLoss 1)) (ε' - G.toEuclideanLin h_star) =
        ε' - G.toEuclideanLin h_star := by
      ext i
      rw [vecMap_apply, deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_abs_le (hε' i).le]
    have hkkt : Gᵀ.toEuclideanLin (vecMap (deriv (scalarHuberLoss 1))
        (ε' - G.toEuclideanLin h_star)) = ((n : ℝ) * 0) • h_star := by
      rw [hvec_id, map_sub, mul_zero, zero_smul]
      rw [show Gᵀ.toEuclideanLin (G.toEuclideanLin h_star) = M₀.toEuclideanLin h_star by
        ext j; simp [M₀, Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hM₀_h, sub_self]
    have hmin_star : IsMinOn (mEstimatorObj (scalarHuberLoss 1) G ε') Set.univ h_star := by
      have hm0 := isMinOn_ridgeMEstimatorObj_of_kkt hn (convexOn_scalarHuberLoss zero_le_one)
        (differentiable_scalarHuberLoss zero_le_one) le_rfl hkkt
      simpa [show ridgeMEstimatorObj (scalarHuberLoss 1) 0 G ε' =
          mEstimatorObj (scalarHuberLoss 1) G ε' from
        funext (ridgeMEstimatorObj_zero_mu _ G ε')] using hm0
    have hscore_eq := vecMap_eq_of_isMinOn_mEstimatorObj hn (convexOn_scalarHuberLoss zero_le_one)
      (differentiable_scalarHuberLoss zero_le_one) lipschitzWith_deriv_scalarHuberLoss_one G
      (isMinOn_minNormMEstimator hn (convexOn_scalarHuberLoss zero_le_one)
        (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss G ε') hmin_star
    have hres_eq : ε' - G.toEuclideanLin h₀ = ε' - G.toEuclideanLin h_star := by
      ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hscore_eq
      rw [hvec_id] at hi; exact huberDeriv_one_eq_iff_of_abs_lt_one (hε' i) hi
    have hG_eq : G.toEuclideanLin (h₀ - h_star) = 0 := by
      rw [map_sub, sub_eq_zero]; simpa using congrArg (fun v ↦ ε' - v) hres_eq
    have hsub_zero : h₀ - h_star = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM₀).2
        (fun h0 ↦ hne (WithLp.ofLp_injective 2 h0))
      rw [star_trivial, dotProduct_gram_eq_norm_sq G (h₀ - h_star).ofLp,
        show WithLp.toLp 2 (h₀ - h_star).ofLp = h₀ - h_star from rfl, hG_eq, norm_zero,
        zero_pow two_ne_zero] at hpos
      exact lt_irrefl 0 hpos
    exact sub_eq_zero.mp hsub_zero
  refine ⟨hpt ε hres, ?_⟩
  rw [jacobianTrace_sub_linear G M₀ (fun ε' ↦ minNormMEstimator (scalarHuberLoss 1) G ε')
    ε hres hpt]
  have htr_prod : (G * M₀⁻¹ * Gᵀ).trace = (p : ℝ) := by
    calc (G * M₀⁻¹ * Gᵀ).trace = (Gᵀ * (G * M₀⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = (M₀ * M₀⁻¹).trace := by rw [← Matrix.mul_assoc]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ).trace := by
          rw [Matrix.mul_nonsing_inv M₀ hM₀.det_pos.ne'.isUnit]
      _ = (p : ℝ) := by simp
  rw [htr_prod]

/-- Exact ridge formula and Jacobian trace `n - p + n μ tr[(Gᵀ G + n μ I)⁻¹]` for
`ridgeMEstimator (scalarHuberLoss 1)` when all residual coordinates lie strictly inside
`(-1, 1)`. -/
theorem ridgeMEstimator_huber_eq_and_trace {n p : ℕ} (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ)
    (G : Matrix (Fin n) (Fin p) ℝ) {ε : EuclideanSpace ℝ (Fin n)}
    (hres : ∀ i : Fin n, |(ε - G.toEuclideanLin
      ((Gᵀ * G + ((n : ℝ) * μ) • 1)⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε))) i| < 1) :
    ridgeMEstimator (scalarHuberLoss 1) μ G ε =
        (Gᵀ * G + ((n : ℝ) * μ) • 1)⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε) ∧
      jacobianTrace (fun ε' ↦ vecMap (deriv (scalarHuberLoss 1))
          (ε' - G.toEuclideanLin (ridgeMEstimator (scalarHuberLoss 1) μ G ε'))) ε =
        (n : ℝ) - (p : ℝ) + ((n : ℝ) * μ) * (Gᵀ * G + ((n : ℝ) * μ) • 1)⁻¹.trace := by
  let c : ℝ := (n : ℝ) * μ; have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hμ
  let M₁ : Matrix (Fin p) (Fin p) ℝ := Gᵀ * G + c • 1
  have hM₁ : M₁.PosDef := (show Gᵀ * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) * G + c • 1 = M₁
    by simp [M₁]) ▸ (posDef_gram_add_smul (fun _ : Fin n ↦ zero_le_one) hc G).2.1
  let hLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun ε' ↦ M₁⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε')
  have hpt : ∀ ε' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, |(ε' - G.toEuclideanLin (hLin ε')) i| < 1) →
      ridgeMEstimator (scalarHuberLoss 1) μ G ε' = hLin ε' := fun ε' hε' ↦ by
    let h_star := hLin ε'
    have hM₁_h : M₁.toEuclideanLin h_star = Gᵀ.toEuclideanLin ε' := by
      dsimp [h_star, hLin]; rw [← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM₁.det_pos.ne' _
    have hvec_id : vecMap (deriv (scalarHuberLoss 1)) (ε' - G.toEuclideanLin h_star) =
        ε' - G.toEuclideanLin h_star := by
      ext i
      rw [vecMap_apply, deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_abs_le (hε' i).le]
    have hkkt : Gᵀ.toEuclideanLin (vecMap (deriv (scalarHuberLoss 1))
        (ε' - G.toEuclideanLin h_star)) = c • h_star := by
      rw [hvec_id, map_sub, show Gᵀ.toEuclideanLin (G.toEuclideanLin h_star) =
        M₁.toEuclideanLin h_star - c • h_star by
          ext j; simp [M₁, Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hM₁_h]; abel
    exact (eq_ridgeMEstimator_of_isMinOn hμ (convexOn_scalarHuberLoss zero_le_one)
      (differentiable_scalarHuberLoss zero_le_one)
      (isMinOn_ridgeMEstimatorObj_of_kkt hn (convexOn_scalarHuberLoss zero_le_one)
        (differentiable_scalarHuberLoss zero_le_one) hμ.le hkkt)).symm
  refine ⟨hpt ε hres, ?_⟩
  rw [jacobianTrace_sub_linear G M₁ (fun ε' ↦ ridgeMEstimator (scalarHuberLoss 1) μ G ε')
    ε hres hpt]
  have htr_prod : (G * M₁⁻¹ * Gᵀ).trace = (p : ℝ) - c * M₁⁻¹.trace := by
    calc (G * M₁⁻¹ * Gᵀ).trace = ((Gᵀ * G) * M₁⁻¹).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = ((M₁ - c • (1 : Matrix (Fin p) (Fin p) ℝ)) * M₁⁻¹).trace := by
          rw [show Gᵀ * G = M₁ - c • (1 : Matrix (Fin p) (Fin p) ℝ) by simp [M₁]]
      _ = (1 - c • M₁⁻¹).trace := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_nonsing_inv M₁ hM₁.det_pos.ne'.isUnit]
      _ = (p : ℝ) - c * M₁⁻¹.trace := by
          rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  rw [htr_prod]; dsimp [c]; ring

/-- Operator-norm bound `‖(Gᵀ G + c I)⁻¹ Gᵀ ε‖ ≤ κ⁻¹ ‖ε‖` whenever `κ ‖v‖ ≤ ‖G v‖`. -/
theorem norm_inv_gram_add_smul_mul_le {n p : ℕ} {G : Matrix (Fin n) (Fin p) ℝ}
    {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (hG_low : ∀ v : EuclideanSpace ℝ (Fin p), κ * ‖v‖ ≤ ‖G.toEuclideanLin v‖)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM_eq : M = Gᵀ * G + c • 1) (hM : M.PosDef)
    (ε : EuclideanSpace ℝ (Fin n)) : ‖M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε)‖ ≤ κ⁻¹ * ‖ε‖ := by
  let h := M⁻¹.toEuclideanLin (Gᵀ.toEuclideanLin ε)
  have hM_h : M.toEuclideanLin h = Gᵀ.toEuclideanLin ε := by
    dsimp [h]; rw [← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM.det_pos.ne' _
  have hGG : M.toEuclideanLin h = Gᵀ.toEuclideanLin (G.toEuclideanLin h) + c • h := by
    rw [hM_eq]; ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hconj : Gᵀ = Gᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  have inner_adj : ∀ y : EuclideanSpace ℝ (Fin p),
      ⟪G.toEuclideanLin y, ε⟫_ℝ = ⟪y, Gᵀ.toEuclideanLin ε⟫_ℝ := fun y ↦ by
    rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hquad : ‖G.toEuclideanLin h‖ ^ 2 + c * ‖h‖ ^ 2 = ⟪G.toEuclideanLin h, ε⟫_ℝ := by
    have h1 : ⟪h, Gᵀ.toEuclideanLin (G.toEuclideanLin h)⟫_ℝ = ‖G.toEuclideanLin h‖ ^ 2 := by
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [inner_adj h, ← hM_h, hGG, inner_add_right, h1, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hG_norm : ‖G.toEuclideanLin h‖ ≤ ‖ε‖ := by
    have hnn : 0 ≤ c * ‖h‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (G.toEuclideanLin h) ε)
    have hsq : ‖G.toEuclideanLin h‖ ^ 2 ≤ ‖G.toEuclideanLin h‖ * ‖ε‖ := by linarith
    by_cases hz : ‖G.toEuclideanLin h‖ = 0
    · rw [hz]; exact norm_nonneg _
    · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
        (by simpa [sq, mul_comm ‖ε‖] using hsq)
  calc ‖h‖ = κ⁻¹ * (κ * ‖h‖) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    _ ≤ κ⁻¹ * ‖G.toEuclideanLin h‖ := mul_le_mul_of_nonneg_left (hG_low h) (inv_pos.mpr hκ).le
    _ ≤ κ⁻¹ * ‖ε‖ := mul_le_mul_of_nonneg_left hG_norm (inv_pos.mpr hκ).le

end LinearAlgebraAndKKT

/-! ### 3. Quantitative Concentration Bounds -/

section TailBounds

/-- Measurability of the Euclidean operator norm `G ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem measurable_toEuclideanCLM_opNorm_aux (n k : ℕ) :
    Measurable (fun G : Matrix (Fin n) (Fin k) ℝ ↦
      ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  let L : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun G H ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun r G ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  exact (L.continuous_of_finiteDimensional.norm).measurable

private lemma lipschitzWith_opNorm_euclidean_aux (n k : ℕ) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n × Fin k) ↦
      ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  let A : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ u (i, j)
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ v (i, j)
  have hrev : |‖A.toEuclideanLin.toContinuousLinearMap‖ -
    ‖B.toEuclideanLin.toContinuousLinearMap‖| ≤
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [show (A - B).toEuclideanLin.toContinuousLinearMap = A.toEuclideanLin.toContinuousLinearMap -
      B.toEuclideanLin.toContinuousLinearMap by ext x i; simp [Matrix.toLpLin_apply]]
    exact abs_norm_sub_norm_le _ _
  open scoped Matrix.Norms.Frobenius in
  have hop_frob : ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A - B‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (frobenius_opNorm_le_toEuclideanLin (A - B))
  open scoped Matrix.Norms.Frobenius in
  have hfrob_eq : ‖A - B‖ = ‖u - v‖ := by
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
    · rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [A, B, Real.norm_eq_abs, sq_abs]
    · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.frobenius_norm_def,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; simp [A, B, Real.norm_eq_abs, sq_abs]
  exact hrev.trans (hop_frob.trans_eq hfrob_eq)

/-- Gaussian operator-norm tail bound `ℙ(‖G‖_op > 3 √n) ≤ 1 / n` for `1 ≤ n` and `k ≤ n`. -/
theorem prob_opNorm_stdGaussianMatrix_gt_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | 3 * Real.sqrt (n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      1 / (n : ℝ) := by
  refine (measureReal_mono (s₂ := {G : Matrix (Fin n) (Fin k) ℝ |
      3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖})
    (fun G hG ↦ by simpa only [mem_ofPred_eq] using le_of_lt (by simpa [mem_ofPred_eq] using hG))
    (measure_ne_top _ _)).trans ?_
  let f : EuclideanSpace ℝ (Fin n × Fin k) → ℝ := fun v ↦
    ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin k))
  have hP : μ.PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin n × Fin k))
  have hf : LipschitzWith (1 : ℝ≥0) f := lipschitzWith_opNorm_euclidean_aux n k
  have hf_mem : MemLp f 2 μ := by
    have hid2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
    refine ((memLp_const |f 0|).add hid2.norm).mono'
      hf.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    have hdist : |f v - f 0| ≤ ‖v‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul v 0
    rw [Real.norm_eq_abs]
    change |f v| ≤ |f 0| + ‖v‖
    linarith [(abs_sub_abs_le_abs_sub (f v) (f 0)).trans hdist]
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n k
  have hint_eq : ∫ v, f v ∂μ =
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂TauCeti.Probability.stdGaussianMatrix n k := by
    dsimp only [μ]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      hf.continuous.measurable.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
  have h1_op (m : ℕ) : ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [one_mul]; simp
  have h1_tr (m : ℕ) : ((1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * 1).trace = (m : ℝ) := by simp
  have hcomp_bd := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)
  have heq_G : ∫ G, ‖((1 : Matrix (Fin n) (Fin n) ℝ) * G *
      (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin.toContinuousLinearMap‖
      ∂(TauCeti.Probability.stdGaussianMatrix n k) =
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix n k) :=
    integral_congr_ae (ae_of_all _ fun G ↦ by simp)
  rw [heq_G, h1_tr, h1_tr] at hcomp_bd
  have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hint_bd : ∫ v, f v ∂μ ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [hint_eq]
    calc ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂TauCeti.Probability.stdGaussianMatrix n k
        ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (k : ℝ) +
          Real.sqrt (n : ℝ) *
            ‖(1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap‖ := hcomp_bd
      _ ≤ 1 * Real.sqrt (k : ℝ) + Real.sqrt (n : ℝ) * 1 := by gcongr; exacts [h1_op n, h1_op k]
      _ ≤ Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by rw [one_mul, mul_one]; gcongr
      _ = 2 * Real.sqrt (n : ℝ) := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_le : variance f μ ≤ 1 := by
    have hv := hP.variance_le_of_lipschitzWith zero_le_one hf hf_mem
    simpa using hv
  have hcheb : μ.real {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ≤ 1 / (n : ℝ) := by
    have hcheb_abs := meas_ge_le_variance_div_sq hf_mem (Real.sqrt_pos.mpr hn_pos)
    have hsub_abs : {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ⊆
        {v | Real.sqrt (n : ℝ) ≤ |f v - μ[f]|} := fun v hv ↦ by
      simp only [mem_ofPred_eq] at hv ⊢
      exact hv.trans (le_abs_self _)
    have hreal_cheb : μ.real {v | Real.sqrt (n : ℝ) ≤ |f v - μ[f]|} ≤
        variance f μ / (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg f μ) (sq_nonneg _)) hcheb_abs
    refine (measureReal_mono hsub_abs (measure_ne_top _ _)).trans (hreal_cheb.trans ?_)
    rw [Real.sq_sqrt hn_pos.le]
    exact div_le_div_of_nonneg_right hvar_le hn_pos.le
  have hpre_sub : (fun G : Matrix (Fin n) (Fin k) ℝ ↦ WithLp.toLp 2 fun q : Fin n × Fin k ↦
      G q.1 q.2) ⁻¹' {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ⊇
      {G | 3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG; simp only [mem_preimage, mem_ofPred_eq, f] at hG ⊢
    have hnorm_eq :
        ‖(Matrix.of fun i j ↦ (WithLp.toLp 2 fun q : Fin n × Fin k ↦ G q.1 q.2)
          (i, j)).toEuclideanLin.toContinuousLinearMap‖ =
          ‖G.toEuclideanLin.toContinuousLinearMap‖ := rfl
    linarith
  have hprob_le :=
    (measureReal_mono hpre_sub (measure_ne_top _ _)).trans_eq (congrArg ENNReal.toReal
    (hmp.measure_preimage (measurableSet_le measurable_const
      (hf.continuous.measurable.sub measurable_const)).nullMeasurableSet))
  exact hprob_le.trans hcheb

/-- A finite `(1 / 30)`-covering net of the unit sphere in `EuclideanSpace ℝ (Fin p)` of
cardinality at most `61 ^ p`. -/
theorem exists_sphere_covering_finset (p : ℕ) (hp : 1 ≤ p) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin p)),
      N.card ≤ 61 ^ p ∧
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → ∃ u ∈ N, ‖v - u‖ ≤ 1 / 30) := by
  let E := EuclideanSpace ℝ (Fin p)
  let S : Set E := Metric.sphere (0 : E) 1
  have hS_tb : TotallyBounded S := (isCompact_sphere (0 : E) 1).totallyBounded
  obtain ⟨M, -, hM_fin, hM_cov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (by norm_num : (1 / 60 : ℝ≥0) ≠ 0) hS_tb
  have hex_lt : Metric.externalCoveringNumber (1 / 60) S < ⊤ :=
    hM_cov.externalCoveringNumber_le_encard.trans_lt hM_fin.encard_lt_top
  have hpack_lt : Metric.packingNumber (1 / 30) S < ⊤ := by
    have hle := Metric.packingNumber_two_mul_le_externalCoveringNumber (1 / 60) S
    rw [show (2 : ℝ≥0) * (1 / 60 : ℝ≥0) = (1 / 30 : ℝ≥0) by ext; norm_num] at hle
    exact hle.trans_lt hex_lt
  have hne_top : Metric.packingNumber (1 / 30) S ≠ ⊤ := hpack_lt.ne
  let C : Set E := Metric.maximalSeparatedSet (1 / 30) S
  have hC_sub : C ⊆ S := Metric.maximalSeparatedSet_subset
  have hC_sep : Metric.IsSeparated ((1 / 30 : ℝ≥0) : ℝ≥0∞) C :=
    Metric.isSeparated_maximalSeparatedSet
  have hC_cov : Metric.IsCover (1 / 30) S C := Metric.isCover_maximalSeparatedSet hne_top
  have hC_fin : C.Finite := Set.encard_lt_top_iff.mp
    ((Metric.encard_maximalSeparatedSet hne_top) ▸ hpack_lt)
  let N : Finset E := hC_fin.toFinset
  have hN_sub : ∀ u ∈ N, ‖u‖ = 1 := fun u hu ↦ by
    have huS : u ∈ S := hC_sub (hC_fin.mem_toFinset.mp hu)
    simpa [S, dist_zero_right] using huS
  have hN_cov : ∀ v : E, ‖v‖ = 1 → ∃ u ∈ N, ‖v - u‖ ≤ 1 / 30 := fun v hv ↦ by
    have hvS : v ∈ S := by simpa [S, dist_zero_right] using hv
    have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hC_cov) hvS
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨u, huC, hvu⟩ := hmem
    refine ⟨u, hC_fin.mem_toFinset.mpr huC, ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hvu
  have hdisj : Set.Pairwise (N : Set E) fun u v ↦
      Disjoint (Metric.ball u (1 / 60 : ℝ)) (Metric.ball v (1 / 60 : ℝ)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, hC_fin.mem_toFinset] at hu hv
    have hsep_pair := (hC_sep.subset (Set.pair_subset hu hv))
    have hdist_lt : ((1 / 30 : ℝ≥0) : ℝ≥0∞) < edist u v :=
      ((Metric.isSeparated_insert).mp hsep_pair).2 v (Set.mem_singleton v) huv
    have hdist_real : (1 / 30 : ℝ) < dist u v := by
      rw [edist_nndist, ENNReal.coe_lt_coe] at hdist_lt
      exact NNReal.coe_lt_coe.mpr hdist_lt
    refine Set.disjoint_left.mpr fun z hzu hzv ↦ ?_
    rw [Metric.mem_ball] at hzu hzv
    have htri : dist u v ≤ dist z u + dist z v := by
      rw [dist_comm z u]; exact dist_triangle u z v
    linarith
  have hball_sub : ∀ u ∈ N, Metric.ball u (1 / 60 : ℝ) ⊆ Metric.ball (0 : E) (61 / 60 : ℝ) :=
    fun u hu z hz ↦ by
      rw [Metric.mem_ball] at hz ⊢
      have hu1 : dist u 0 = 1 := by simpa [dist_zero_right] using hN_sub u hu
      have htri : dist z 0 ≤ dist z u + dist u 0 := dist_triangle z u 0
      linarith
  have hsum_le : ∑ _u ∈ N, volume (Metric.ball (0 : E) (1 / 60 : ℝ)) ≤
      volume (Metric.ball (0 : E) (61 / 60 : ℝ)) := by
    have hcongr : ∑ u ∈ N, volume (Metric.ball u (1 / 60 : ℝ)) =
        ∑ _u ∈ N, volume (Metric.ball (0 : E) (1 / 60 : ℝ)) :=
      Finset.sum_congr rfl fun u _ ↦ Measure.addHaar_ball_center volume u (1 / 60 : ℝ)
    rw [← hcongr, ← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset fun u hu ↦ hball_sub u hu)
  have : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun x : E ↦ x ⟨0, hp⟩) h⟩⟩
  have hfinrank : Module.finrank ℝ E = p := finrank_euclideanSpace_fin
  rw [Finset.sum_const, nsmul_eq_mul,
    Measure.addHaar_ball volume (0 : E) (by norm_num : (0 : ℝ) ≤ 1 / 60),
    Measure.addHaar_ball volume (0 : E) (by norm_num : (0 : ℝ) ≤ 61 / 60),
    hfinrank, ← mul_assoc] at hsum_le
  have hball1_pos : (0 : ℝ) < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hsum_real : ((N.card : ℝ) * (1 / 60 : ℝ) ^ p) * (volume (Metric.ball (0 : E) 1)).toReal ≤
      (61 / 60 : ℝ) ^ p * (volume (Metric.ball (0 : E) 1)).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne) hsum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have h_real : (N.card : ℝ) * (1 / 60 : ℝ) ^ p ≤ (61 / 60 : ℝ) ^ p :=
    le_of_mul_le_mul_right hsum_real hball1_pos
  have hcard_real : (N.card : ℝ) ≤ (61 : ℝ) ^ p := by
    have h60_pos : (0 : ℝ) < (60 : ℝ) ^ p := by positivity
    calc (N.card : ℝ) = ((N.card : ℝ) * (1 / 60 : ℝ) ^ p) * (60 : ℝ) ^ p := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ (61 / 60 : ℝ) ^ p * (60 : ℝ) ^ p := mul_le_mul_of_nonneg_right h_real h60_pos.le
      _ = (61 : ℝ) ^ p := by rw [← mul_pow]; norm_num
  exact ⟨N, by exact_mod_cast hcard_real, hN_sub, hN_cov⟩

/-- For any fixed unit vector `u`, `‖G u‖^2` has `chiSquaredMeasure n` law and satisfies the
lower tail bound `ℙ(‖G u‖^2 ≤ n / 25) ≤ exp(12 n / 25) * 25^(-n/2)`. -/
theorem prob_stdGaussianMatrix_apply_norm_sq_le {n p : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix n p).real
        {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ≤
      Real.exp (12 * (n : ℝ) / 25) * (25 : ℝ) ^ (-(n : ℝ) / 2) := by
  let R : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j
  have hR : Rᵀ * R = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, R]
    have hsq : ∑ j : Fin p, u j * u j = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq, hu, one_pow]
  let f₁ : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin 1) ℝ := fun G ↦ G * R
  let f₂ : Matrix (Fin n) (Fin 1) ℝ → (Fin n × Fin 1 → ℝ) := fun A q ↦ A q.1 q.2
  let f₃ : (Fin n × Fin 1 → ℝ) → (Fin n → ℝ) := fun x i ↦ x (i, 0)
  let f₄ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, y i ^ 2
  have hmp₁ : MeasurePreserving f₁ (TauCeti.Probability.stdGaussianMatrix n p)
      (TauCeti.Probability.stdGaussianMatrix n 1) :=
    TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hR
  have hmp₂ : MeasurePreserving f₂ (TauCeti.Probability.stdGaussianMatrix n 1)
      (Measure.pi fun _ : Fin n × Fin 1 ↦ gaussianReal 0 1) :=
    TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n 1
  have hmp₃ : MeasurePreserving f₃ (Measure.pi fun _ : Fin n × Fin 1 ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    have hm : Measurable f₃ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, 0)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
      show f₃ ⁻¹' Set.univ.pi s = Set.univ.pi (fun q : Fin n × Fin 1 ↦ s q.1) by
        ext x; simp [f₃, Set.mem_pi, Fin.forall_fin_one],
      Measure.pi_pi, Fintype.prod_prod_type]
    simp
  have hmp₄ : MeasurePreserving f₄ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (TauCeti.Probability.chiSquaredMeasure n) := by
    refine ⟨Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2, ?_⟩
    have hm := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) 1
    simpa [f₄] using hm
  have hmp : MeasurePreserving (f₄ ∘ f₃ ∘ f₂ ∘ f₁) (TauCeti.Probability.stdGaussianMatrix n p)
      (TauCeti.Probability.chiSquaredMeasure n) :=
    hmp₄.comp (hmp₃.comp (hmp₂.comp hmp₁))
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) := ⟨by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have heq_fn : f₄ ∘ f₃ ∘ f₂ ∘ f₁ =
      fun G : Matrix (Fin n) (Fin p) ℝ ↦ ‖G.toEuclideanLin u‖ ^ 2 := by
    funext G
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f₃, f₂, f₁, R, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]
  have hE_meas : MeasurableSet {x : ℝ | x ≤ (n : ℝ) / 25} :=
    measurableSet_le measurable_id measurable_const
  have hpre : (TauCeti.Probability.stdGaussianMatrix n p).real
        {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} =
      (TauCeti.Probability.chiSquaredMeasure n).real {x : ℝ | x ≤ (n : ℝ) / 25} := by
    have hset : {G : Matrix (Fin n) (Fin p) ℝ | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} =
        (f₄ ∘ f₃ ∘ f₂ ∘ f₁) ⁻¹' {x : ℝ | x ≤ (n : ℝ) / 25} := by
      ext G; simp [heq_fn]
    rw [Measure.real, Measure.real, hset, hmp.measure_preimage hE_meas.nullMeasurableSet]
  have hint : Integrable (fun x : ℝ ↦ Real.exp ((-12 : ℝ) * x))
      (TauCeti.Probability.chiSquaredMeasure n) := by
    have hmem : (-12 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure n) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hn)]
      norm_num
    simpa [integrableExpSet] using hmem
  have hch := measure_le_le_exp_mul_mgf ((n : ℝ) / 25) (by norm_num : (-12 : ℝ) ≤ 0) hint
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (k := (n : ℝ)) (Nat.cast_nonneg n)
    (by norm_num : (-12 : ℝ) < 2⁻¹)
  rw [show (1 : ℝ) - 2 * (-12 : ℝ) = 25 by norm_num] at hmgf
  rw [hpre]
  refine hch.trans_eq ?_
  rw [show (fun ω : ℝ ↦ ω) = id from rfl, hmgf,
    show -(-12 : ℝ) * ((n : ℝ) / 25) = 12 * (n : ℝ) / 25 by ring,
    show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]

/-- Deterministic singular-value lower bound from an upper operator-norm bound and a sphere
`(1 / 30)`-covering net: if `‖G‖_op ≤ 3 √n` and `√n / 5 ≤ ‖G u‖` on `N`, then
`(√n / 10) * ‖v‖ ≤ ‖G v‖` for every `v`. -/
theorem norm_ge_of_net_and_opNorm {n p : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin p))}
    (hcov : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → ∃ u ∈ N, ‖v - u‖ ≤ 1 / 30)
    {G : Matrix (Fin n) (Fin p) ℝ}
    (hop : ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ))
    (hnet : ∀ u ∈ N, Real.sqrt (n : ℝ) / 5 ≤ ‖G.toEuclideanLin u‖) :
    ∀ v : EuclideanSpace ℝ (Fin p), Real.sqrt (n : ℝ) / 10 * ‖v‖ ≤ ‖G.toEuclideanLin v‖ := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin p) := (‖v‖⁻¹) • v
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨u, huN, hwu⟩ := hcov w hw_norm
  have hGu : Real.sqrt (n : ℝ) / 5 ≤ ‖G.toEuclideanLin u‖ := hnet u huN
  have hGdiff : ‖G.toEuclideanLin (u - w)‖ ≤ Real.sqrt (n : ℝ) / 10 := by
    calc ‖G.toEuclideanLin (u - w)‖
        = ‖G.toEuclideanLin.toContinuousLinearMap (u - w)‖ := rfl
      _ ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖ * ‖u - w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (3 * Real.sqrt (n : ℝ)) * (1 / 30) :=
          mul_le_mul hop (by rwa [norm_sub_rev]) (norm_nonneg _) (by positivity)
      _ = Real.sqrt (n : ℝ) / 10 := by ring
  have htri : ‖G.toEuclideanLin u‖ ≤ ‖G.toEuclideanLin w‖ + ‖G.toEuclideanLin (u - w)‖ := by
    have hsplit : G.toEuclideanLin u = G.toEuclideanLin w + G.toEuclideanLin (u - w) := by
      rw [← map_add]; simp
    rw [hsplit]
    exact norm_add_le _ _
  have hw_ge : Real.sqrt (n : ℝ) / 10 ≤ ‖G.toEuclideanLin w‖ := by linarith
  have hGw_eq : ‖G.toEuclideanLin w‖ = ‖v‖⁻¹ * ‖G.toEuclideanLin v‖ := by
    dsimp [w]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  rw [hGw_eq] at hw_ge
  have hm := mul_le_mul_of_nonneg_right hw_ge hv_pos.le
  rwa [mul_comm (‖v‖⁻¹ * _) _, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hm

/-- Union bound on the sphere-net failure event for `16 ≤ n` and `p = n / 4`:
`ℙ(∃ u ∈ N, ‖G u‖^2 ≤ n / 25) ≤ 40 / n`. -/
theorem prob_sphere_net_bad_le {n : ℕ} (hn : 16 ≤ n)
    {N : Finset (EuclideanSpace ℝ (Fin (n / 4)))} (hN_card : N.card ≤ 61 ^ (n / 4))
    (hN_unit : ∀ u ∈ N, ‖u‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix n (n / 4)).real
        {G | ∃ u ∈ N, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ≤ 40 / (n : ℝ) := by
  let p := n / 4
  have hn1 : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by dsimp [p]; omega
  have h4p : 4 * p ≤ n := by dsimp [p]; omega
  have hn5p : n ≤ 5 * p := by dsimp [p]; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  let μG := TauCeti.Probability.stdGaussianMatrix n p
  have hunion : {G : Matrix (Fin n) (Fin p) ℝ | ∃ u ∈ N, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} =
      ⋃ u ∈ N, {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} := by
    ext G; simp
  have hsum_enn : μG (⋃ u ∈ N, {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25}) ≤
      ∑ u ∈ N, μG {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} :=
    MeasureTheory.measure_biUnion_finset_le _ _
  have hsum_real : μG.real {G | ∃ u ∈ N, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ≤
      ∑ u ∈ N, μG.real {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} := by
    change (μG {G | ∃ u ∈ N, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25}).toReal ≤
      ∑ u ∈ N, (μG {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25}).toReal
    rw [hunion]
    have hfin : ∑ u ∈ N, μG {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    exact (ENNReal.toReal_mono hfin hsum_enn).trans_eq (ENNReal.toReal_sum fun _ _ ↦
      measure_ne_top _ _)
  have heach : ∀ u ∈ N, μG.real {G | ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25} ≤
      (Real.exp (12 / 25 : ℝ) / 5) ^ n := fun u hu ↦ by
    have hb := prob_stdGaussianMatrix_apply_norm_sq_le hn1 (hN_unit u hu)
    refine hb.trans_eq ?_
    have hexp_eq : Real.exp (12 * (n : ℝ) / 25) = (Real.exp (12 / 25 : ℝ)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h25_eq : (25 : ℝ) ^ (-(n : ℝ) / 2) = ((5 : ℝ) ^ n)⁻¹ := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (5 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      push_cast
      rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hexp_eq, h25_eq, ← div_eq_mul_inv, div_pow]
  have hbase_nn : 0 ≤ Real.exp (12 / 25 : ℝ) / 5 := by positivity
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hbase_le1 : Real.exp (12 / 25 : ℝ) / 5 ≤ 1 := by
    have h1 : Real.exp (12 / 25 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hpow4 : (Real.exp (12 / 25 : ℝ) / 5) ^ n ≤ (9 / 625 : ℝ) ^ p := by
    have h1 : (Real.exp (12 / 25 : ℝ) / 5) ^ n ≤ (Real.exp (12 / 25 : ℝ) / 5) ^ (4 * p) :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 h4p
    have h2 : (Real.exp (12 / 25 : ℝ) / 5) ^ (4 * p) =
        ((Real.exp (12 / 25 : ℝ)) ^ 4 / 625) ^ p := by
      rw [pow_mul, div_pow, show (5 : ℝ) ^ 4 = 625 by norm_num]
    have h3 : (Real.exp (12 / 25 : ℝ)) ^ 4 ≤ 9 := by
      calc (Real.exp (12 / 25 : ℝ)) ^ 4 = Real.exp ((4 : ℕ) * (12 / 25 : ℝ)) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by push_cast; norm_num)
        _ = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp1_lt3.le 2
        _ = 9 := by norm_num
    have h4 : ((Real.exp (12 / 25 : ℝ)) ^ 4 / 625) ^ p ≤ (9 / 625 : ℝ) ^ p :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h3 (by norm_num)) p
    exact h1.trans (h2 ▸ h4)
  have hbern : (549 / 625 : ℝ) ^ p ≤ 8 / (p : ℝ) := by
    have hge : 1 + (p : ℝ) * (76 / 549 : ℝ) ≤ (625 / 549 : ℝ) ^ p := by
      simpa only [show (1 : ℝ) + (76 / 549 : ℝ) = 625 / 549 by norm_num] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 76 / 549) p
    have hp8 : (p : ℝ) / 8 ≤ (625 / 549 : ℝ) ^ p := by linarith
    calc (549 / 625 : ℝ) ^ p = ((625 / 549 : ℝ) ^ p)⁻¹ := by
          rw [← inv_pow]; congr 1; norm_num
      _ ≤ ((p : ℝ) / 8)⁻¹ := inv_anti₀ (by positivity) hp8
      _ = 8 / (p : ℝ) := by rw [inv_div]
  have h40 : 8 / (p : ℝ) ≤ 40 / (n : ℝ) := by
    rw [div_le_div_iff₀ hp_pos hn_pos]
    have hn_real : (n : ℝ) ≤ 5 * (p : ℝ) := by exact_mod_cast hn5p
    linarith
  calc μG.real {G | ∃ u ∈ N, ‖G.toEuclideanLin u‖ ^ 2 ≤ (n : ℝ) / 25}
      ≤ ∑ _u ∈ N, (Real.exp (12 / 25 : ℝ) / 5) ^ n :=
        hsum_real.trans (Finset.sum_le_sum fun u hu ↦ heach u hu)
    _ = (N.card : ℝ) * (Real.exp (12 / 25 : ℝ) / 5) ^ n := by simp
    _ ≤ (61 : ℝ) ^ p * (9 / 625 : ℝ) ^ p :=
        mul_le_mul (by exact_mod_cast hN_card) hpow4 (by positivity) (by positivity)
    _ = (549 / 625 : ℝ) ^ p := by rw [← mul_pow]; norm_num
    _ ≤ 40 / (n : ℝ) := hbern.trans h40

end TailBounds

end Papers.arxiv_2312_13257

end
