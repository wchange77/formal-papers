module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.PointwiseRecovery

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Pointwise Recovery Guarantees for PnP with Neural Network Denoisers

This module formalizes Section 3.4 and Section 5.4 of Wolf, Fadili, Guo, and He
(arXiv:2607.29525):

1. **Exact 2-Layer ReLU Identity Network**:
   - `reluIdANN`: explicit 2-layer ReLU network realizing the identity map on `ℝ^r`, with
     `reluIdANN_inDim`, `reluIdANN_outDim`, `reluIdANN_length`, `reluIdANN_realizeEuclidVec`,
     and `reluIdANN_lipschitz`.
2. **Laurent–Massart Chi-Squared and Gaussian Norm Concentration**:
   - `laurent_massart_chiSq_tail`: upper tail bound for standard chi-squared sums of `d`
     independent standard Gaussians.
   - `stdGaussian_norm_tail`: norm concentration `P(√(∑ z_i^2) ≥ √d + t) ≤ exp(-t^2 / 2)`.
   - `noise_sample_norm_tail`: sample norm tail bound for `N` i.i.d. degenerate Gaussian noise
     vectors drawn from `noiseMeasure P S_tilde`.
3. **Theorem 3.11 (`thm:recovery_pointwise_NN`, repaired)**:
   - `nn_denoiser_error_bound` and `nn_pnp_deterministic_bound`: deterministic error estimate
     for empirical-risk-minimizing neural network denoisers.
   - `recovery_pointwise_NN_part1_singVal` and `recovery_pointwise_NN_part1_rayleigh`:
     high-probability recovery over the noise sampling (`≥ 1 - N^{-2}`) under both conical
     contraction repairs (Repair (a) and Repair (b)) with sharp `q^k` initial-error decay.
   - `recovery_pointwise_NN_part2_singVal` and `recovery_pointwise_NN_part2_rayleigh`:
     joint high-probability recovery over both prior and noise samples
     (`≥ 1 - (K₂ + 1) N^{-2}`) combining Part 1 with `max_dist_empirical_high_prob`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

/-! ### 1. Exact 2-Layer ReLU Identity Network -/

section ReluIdentity

private def reluIdLayer1 (r : ℕ) : NeuralNetwork.AffineLayer r (2 * r) where
  weight := Matrix.of fun k j ↦
    if k.val < r then
      if k.val = j.val then (1 : ℝ) else 0
    else
      if k.val - r = j.val then (-1 : ℝ) else 0
  bias := 0

private def reluIdLayer2 (r : ℕ) : NeuralNetwork.AffineLayer (2 * r) r where
  weight := Matrix.of fun i k ↦
    if k.val = i.val then (1 : ℝ)
    else if k.val = i.val + r then (-1 : ℝ)
    else 0
  bias := 0

/-- Explicit 2-layer ReLU identity network on `ℝ^r` mapping `x ↦ relu(x) - relu(-x) = x`,
with hidden width `2 * r`, `4 * r` nonzero weights, and weight entries in `{-1, 0, 1}`. -/
def reluIdANN (r : ℕ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk r r
    (NeuralNetwork.ANNChain.cons (reluIdLayer1 r)
      (NeuralNetwork.ANNChain.single (reluIdLayer2 r)))

@[simp]
lemma reluIdANN_inDim (r : ℕ) : (reluIdANN r).inDim = r := by rfl

@[simp]
lemma reluIdANN_outDim (r : ℕ) : (reluIdANN r).outDim = r := by rfl

@[simp]
lemma reluIdANN_length (r : ℕ) : (reluIdANN r).length = 2 := by rfl

private lemma reluIdLayer1_eval_apply (r : ℕ) (x : Fin r → ℝ) (k : Fin (2 * r)) :
    (reluIdLayer1 r).eval x k =
      if hk : k.val < r then x ⟨k.val, hk⟩ else -x ⟨k.val - r, by omega⟩ := by
  simp only [NeuralNetwork.AffineLayer.eval_apply, reluIdLayer1, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
    · simp
    · intro j _ hj
      have hne : k.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single ⟨k.val - r, by omega⟩]
    · simp
    · intro j _ hj
      have hne : k.val - r ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The 2-layer ReLU identity network realizes the exact identity on `EuclideanSpace ℝ (Fin r)`. -/
@[simp]
theorem reluIdANN_realizeEuclidVec (r : ℕ) (x : EuclideanSpace ℝ (Fin r)) :
    (reluIdANN r).realizeEuclidVec NeuralNetwork.relu
      (reluIdANN_inDim r) (reluIdANN_outDim r) x = x := by
  ext i
  change (reluIdLayer2 r).eval (NeuralNetwork.multidimAct NeuralNetwork.relu
    ((reluIdLayer1 r).eval x.ofLp)) i = x.ofLp i
  set y : Fin (2 * r) → ℝ :=
    NeuralNetwork.multidimAct NeuralNetwork.relu ((reluIdLayer1 r).eval x.ofLp)
  simp only [NeuralNetwork.AffineLayer.eval_apply, reluIdLayer2, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.zero_apply, add_zero]
  let k₁ : Fin (2 * r) := ⟨i.val, by omega⟩
  let k₂ : Fin (2 * r) := ⟨i.val + r, by omega⟩
  have hk₁₂ : k₁ ≠ k₂ := by intro h; have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
  have hsum : ∑ k : Fin (2 * r),
      (if k.val = i.val then (1 : ℝ) else if k.val = i.val + r then (-1 : ℝ) else 0) * y k =
      y k₁ - y k₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
    have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk₁₂.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hk₂_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₂,
        (if k.val = i.val then (1 : ℝ) else if k.val = i.val + r then (-1 : ℝ) else 0) * y k =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne₂ : k ≠ k₂ := (Finset.mem_erase.mp hk).1
      have hne₁ : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hv₁ : k.val ≠ i.val := fun h ↦ hne₁ (Fin.ext h)
      have hv₂ : k.val ≠ i.val + r := fun h ↦ hne₂ (Fin.ext h)
      simp [hv₁, hv₂]
    rw [hrest, add_zero]
    have hval₂ : k₂.val ≠ i.val := by dsimp [k₂]; omega
    simp only [k₁, k₂, ↓reduceIte, hval₂, one_mul, neg_mul, sub_eq_add_neg]
  rw [hsum]
  have hy₁ : y k₁ = NeuralNetwork.relu (x.ofLp i) := by
    simp only [y, NeuralNetwork.multidimAct_apply, reluIdLayer1_eval_apply, k₁, i.isLt,
      ↓reduceDIte]
  have hy₂ : y k₂ = NeuralNetwork.relu (-x.ofLp i) := by
    have hnot : ¬ (k₂.val < r) := by dsimp [k₂]; omega
    simp only [y, NeuralNetwork.multidimAct_apply, reluIdLayer1_eval_apply, hnot, ↓reduceDIte]
    have hfin : (⟨k₂.val - r, by omega⟩ : Fin r) = i := Fin.ext (by dsimp [k₂]; omega)
    rw [hfin]
  rw [hy₁, hy₂, NeuralNetwork.relu_sub_relu_neg]

/-- The 2-layer ReLU identity network is `1`-Lipschitz on `EuclideanSpace ℝ (Fin r)`. -/
theorem reluIdANN_lipschitz (r : ℕ) (x y : EuclideanSpace ℝ (Fin r)) :
    ‖(reluIdANN r).realizeEuclidVec NeuralNetwork.relu (reluIdANN_inDim r) (reluIdANN_outDim r) x -
      (reluIdANN r).realizeEuclidVec NeuralNetwork.relu (reluIdANN_inDim r) (reluIdANN_outDim r)
        y‖ ≤ 1 * ‖x - y‖ := by
  simp [reluIdANN_realizeEuclidVec]

end ReluIdentity

/-! ### 2. Laurent–Massart Chi-Squared and Gaussian Norm Concentration -/

section Concentration

private lemma integrable_and_integral_exp_mul_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp (t * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
        (1 - 2 * t) ^ (-(1 / 2 : ℝ)) := by
  have h12t : 0 < 1 - 2 * t := by linarith
  have ha : 0 < (1 - 2 * t) / 2 := by linarith
  have hprod : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
    intro x
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_vol : Integrable
      (fun x : ℝ ↦ Real.exp (t * x ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
    have hcomm : (fun x : ℝ ↦ Real.exp (t * x ^ 2) * ProbabilityTheory.gaussianPDFReal 0 1 x) =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
      funext x; rw [mul_comm, hprod]
    rw [hcomm]
    exact (integrable_exp_neg_mul_sq ha).const_mul _
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
    simpa [ProbabilityTheory.toReal_gaussianPDF] using hint_vol
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, hprod]
  rw [integral_const_mul, integral_gaussian ((1 - 2 * t) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * t) / 2)) =
      (Real.sqrt (1 - 2 * t))⁻¹ := by
    have hdiv : Real.pi / ((1 - 2 * t) / 2) = (2 * Real.pi) / (1 - 2 * t) := by
      field_simp [ne_of_gt h12t]
    rw [hdiv, Real.sqrt_div (by positivity), div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), one_mul]
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h12t)]

private lemma neg_half_log_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t ≤ t ^ 2 / (1 - 2 * t) := by
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / (1 - 2 * s) + s + (1 / 2 : ℝ) * Real.log (1 - 2 * s)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s : ℝ, s ≤ t →
      HasDerivAt g (2 * s ^ 2 / (1 - 2 * s) ^ 2) s := by
    intro s hs
    have hs1 : 1 - 2 * s ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub
        ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
    have hd_div : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 - 2 * x))
        ((2 * s * (1 - 2 * s) - s ^ 2 * (-2)) / (1 - 2 * s) ^ 2) s :=
      ((hasDerivAt_pow 2 s).fun_div hd1 hs1).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * x))
        ((1 / 2 : ℝ) * (-2 / (1 - 2 * s))) s :=
      (hd1.log hs1).const_mul (1 / 2 : ℝ)
    exact ((hd_div.fun_add (hasDerivAt_id' s)).fun_add hd_log).congr_deriv
      (by field_simp [hs1]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro s hs
      exact (hderiv s hs.2).continuousAt.continuousWithinAt
    · intro s hs
      exact (hderiv s (interior_subset hs).2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv s (interior_subset hs).2).deriv]
      positivity
  have hle : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [g] at hle hg0
  linarith

private lemma chiSq_mgf_bound_le {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (1 - 2 * t) ^ (-(d : ℝ) / 2) ≤ Real.exp ((d : ℝ) * t + (d : ℝ) * (t ^ 2 / (1 - 2 * t))) := by
  have h12t : 0 < 1 - 2 * t := by linarith
  rw [Real.rpow_def_of_pos h12t, Real.exp_le_exp]
  have h1 := neg_half_log_sub_le ht0 ht1
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
  linarith

private lemma laurent_massart_from_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {d : ℕ} (hd : 0 < d)
    (hmgf : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 →
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
      ∫ ω, Real.exp (t * X ω) ∂μ ≤ (1 - 2 * t) ^ (-(d : ℝ) / 2))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * u) + 2 * u ≤ X ω} ≤ Real.exp (-u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [neg_zero, Real.exp_zero, Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set s_d : ℝ := Real.sqrt (d : ℝ)
  set s_u : ℝ := Real.sqrt u
  have hsd_pos : 0 < s_d := Real.sqrt_pos.mpr hd_pos
  have hsu_pos : 0 < s_u := Real.sqrt_pos.mpr hu_pos
  have hsd_sq : s_d ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
  have hsu_sq : s_u ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  set t : ℝ := s_u / (s_d + 2 * s_u)
  have hden_pos : 0 < s_d + 2 * s_u := by linarith
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt hsu_pos) (le_of_lt hden_pos)
  have ht1 : t < 1 / 2 := by
    rw [div_lt_div_iff₀ hden_pos two_pos]; linarith
  have h12t_pos : 0 < 1 - 2 * t := by linarith
  obtain ⟨hint, hint_le⟩ := hmgf t ht0 ht1
  set c : ℝ := (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * u) + 2 * u
  have hsub : {ω | c ≤ X ω} ⊆ {ω | Real.exp (t * c) ≤ Real.exp (t * X ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht0)
  have hmarkov : Real.exp (t * c) * μ.real {ω | Real.exp (t * c) ≤ Real.exp (t * X ω)} ≤
      ∫ ω, Real.exp (t * X ω) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ le_of_lt (Real.exp_pos _))
      hint (Real.exp (t * c))
  have hmeas_le : Real.exp (t * c) * μ.real {ω | c ≤ X ω} ≤
      Real.exp ((d : ℝ) * t + (d : ℝ) * (t ^ 2 / (1 - 2 * t))) := by
    calc Real.exp (t * c) * μ.real {ω | c ≤ X ω}
        ≤ Real.exp (t * c) * μ.real {ω | Real.exp (t * c) ≤ Real.exp (t * X ω)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
            (le_of_lt (Real.exp_pos _))
      _ ≤ ∫ ω, Real.exp (t * X ω) ∂μ := hmarkov
      _ ≤ (1 - 2 * t) ^ (-(d : ℝ) / 2) := hint_le
      _ ≤ Real.exp ((d : ℝ) * t + (d : ℝ) * (t ^ 2 / (1 - 2 * t))) := chiSq_mgf_bound_le ht0 ht1
  have hcancel : (d : ℝ) * t + (d : ℝ) * (t ^ 2 / (1 - 2 * t)) - t * c = -u := by
    have hsqrt_mul : Real.sqrt ((d : ℝ) * u) = s_d * s_u := Real.sqrt_mul (le_of_lt hd_pos) u
    have h12t_eq : 1 - 2 * t = s_d / (s_d + 2 * s_u) := by
      simp only [t]; field_simp [ne_of_gt hden_pos]; ring
    simp only [c, hsqrt_mul, h12t_eq]
    simp only [t]
    rw [← hsd_sq, ← hsu_sq]
    field_simp [ne_of_gt hsd_pos, ne_of_gt hden_pos]
    ring
  have hdiv := div_le_div_of_nonneg_right hmeas_le (le_of_lt (Real.exp_pos (t * c)))
  rw [mul_div_cancel_left₀ _ (ne_of_gt (Real.exp_pos (t * c))), ← Real.exp_sub, hcancel] at hdiv
  exact hdiv

/-- Laurent–Massart chi-squared upper tail bound for `d` i.i.d. standard normal random variables:
`P(∑ z_i^2 ≥ d + 2 √(d u) + 2 u) ≤ exp(-u)` for all `u ≥ 0`. -/
theorem laurent_massart_chiSq_tail {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).real
      {z : Fin d → ℝ | (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * u) + 2 * u ≤ ∑ i : Fin d, (z i) ^ 2} ≤
      Real.exp (-u) := by
  refine laurent_massart_from_mgf hd (fun t ht0 ht1 ↦ ?_) hu
  obtain ⟨hint1, heq1⟩ := integrable_and_integral_exp_mul_sq_gaussianReal ht1
  have hprod : (fun z : Fin d → ℝ ↦ Real.exp (t * ∑ i : Fin d, (z i) ^ 2)) =
      (fun z : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (t * (z i) ^ 2)) := by
    funext z; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  refine ⟨Integrable.fintype_prod (fun _ : Fin d ↦ hint1), ?_⟩
  have hpi := integral_fintype_prod_eq_pow (ι := Fin d) (f := fun x : ℝ ↦ Real.exp (t * x ^ 2))
    (μ := ProbabilityTheory.gaussianReal 0 1)
  rw [hpi, Fintype.card_fin, heq1, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact le_of_eq (by congr 1; ring)

/-- Standard Gaussian Euclidean norm upper tail bound:
`P(√(∑ z_i^2) ≥ √d + t) ≤ exp(-t^2 / 2)` for all `t ≥ 0`. -/
theorem stdGaussian_norm_tail {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1).real
      {z : Fin d → ℝ | Real.sqrt (d : ℝ) + t ≤ Real.sqrt (∑ i : Fin d, (z i) ^ 2)} ≤
      Real.exp (-(t ^ 2) / 2) := by
  have hsub : {z : Fin d → ℝ | Real.sqrt (d : ℝ) + t ≤ Real.sqrt (∑ i : Fin d, (z i) ^ 2)} ⊆
      {z : Fin d → ℝ | (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * (t ^ 2 / 2)) + 2 * (t ^ 2 / 2) ≤
        ∑ i : Fin d, (z i) ^ 2} := by
    intro z hz
    dsimp only [Set.mem_ofPred_eq] at hz ⊢
    have hnn : 0 ≤ ∑ i : Fin d, (z i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : (Real.sqrt (d : ℝ) + t) ^ 2 ≤ ∑ i : Fin d, (z i) ^ 2 := by
      calc (Real.sqrt (d : ℝ) + t) ^ 2
          ≤ (Real.sqrt (∑ i : Fin d, (z i) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hz 2
        _ = ∑ i : Fin d, (z i) ^ 2 := Real.sq_sqrt hnn
    have hcross : Real.sqrt ((d : ℝ) * (t ^ 2 / 2)) ≤ Real.sqrt (d : ℝ) * t := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_self ht h1) (Real.sqrt_nonneg _)
    have hsd : (Real.sqrt (d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hexp : (Real.sqrt (d : ℝ) + t) ^ 2 = (d : ℝ) + 2 * (Real.sqrt (d : ℝ) * t) + t ^ 2 := by
      rw [add_sq, hsd]; ring
    linarith
  have htail := laurent_massart_chiSq_tail hd (u := t ^ 2 / 2) (by positivity)
  rw [show -(t ^ 2 / 2) = -(t ^ 2) / 2 by ring] at htail
  exact le_trans (measureReal_mono hsub (measure_ne_top _ _)) htail

private lemma isProbabilityMeasure_noiseMeasure {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ} :
    IsProbabilityMeasure (noiseMeasure P S_tilde) := by
  rw [noiseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable).mpr inferInstance

/-- Sampled degenerate Gaussian noise norm tail bound: for `N` i.i.d. samples from
`noiseMeasure P S_tilde` (`S_tilde = reducedCov P S_Υ` positive definite),
`P(√(∑ ‖υ_j‖^2) > √(λ_max(S_tilde)) (√(N r) + t)) ≤ exp(-t^2 / 2)` for all `t ≥ 0`. -/
theorem noise_sample_norm_tail {n r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
      {υs : Fin N → EuclideanSpace ℝ (Fin n) |
        Real.sqrt (lambdaMax S_tilde) * (Real.sqrt ((N * r : ℕ) : ℝ) + t) <
          Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2)} ≤
      Real.exp (-(t ^ 2) / 2) := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure
  have hlam_pos : 0 < lambdaMax S_tilde :=
    lt_of_lt_of_le (lambdaMin_pos hS hr) (lambdaMin_le_lambdaMax hS.posSemidef hr)
  set R : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt S_tilde
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S_tilde)
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hR_sq : R * Rᵀ = S_tilde := hS.posSemidef.sqrt_mul_transpose_sqrt
  set g : (Fin r → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ P.toEuclideanLin (R.toEuclideanLin (WithLp.toLp 2 w))
  have hg_cont : Continuous g :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      ((LinearMap.continuous_of_finiteDimensional _).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)))
  have hnoise_eq : noiseMeasure P S_tilde =
      (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.gaussianReal 0 1).map g := by
    have hmap1 : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r))).map
        R.toEuclideanLin = ProbabilityTheory.multivariateGaussian 0 S_tilde := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin r)) (Matrix.PosSemidef.one (n := Fin r)) R 0
      simpa [ProbabilityTheory.multivariateGaussian_zero_one, hR_sq] using h
    rw [noiseMeasure_def, ← hmap1, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
        (LinearMap.continuous_of_finiteDimensional _).measurable,
      Measure.map_map ((LinearMap.continuous_of_finiteDimensional _).comp
        (LinearMap.continuous_of_finiteDimensional _)).measurable
        (PiLp.continuous_toLp 2 _).measurable]
    rfl
  have hnorm_g : ∀ w : Fin r → ℝ, ‖g w‖ ^ 2 ≤ lambdaMax S_tilde * ∑ i : Fin r, (w i) ^ 2 := by
    intro w
    set u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
    have h1 : ‖g w‖ = ‖R.toEuclideanLin u‖ :=
      norm_toEuclideanLin_of_isOrthonormalCols hP (R.toEuclideanLin u)
    have h2 : ‖R.toEuclideanLin u‖ ^ 2 = ⟪S_tilde.toEuclideanLin u, u⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
      have hadj : R.toEuclideanLin.adjoint = R.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR_psd.isHermitian.eq]
      rw [hadj]
      have hmul : R.toEuclideanLin (R.toEuclideanLin u) = S_tilde.toEuclideanLin u := by
        have hcomp := Matrix.toLin_mul
          (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin r) ℝ).toBasis R R
        have hRR : R * R = S_tilde := by nth_rw 2 [← hR_symm]; exact hR_sq
        have hfun := LinearMap.congr_fun hcomp u
        simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal, hRR] using hfun.symm
      rw [hmul]
    have h3 : ‖u‖ ^ 2 = ∑ i : Fin r, (w i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [u, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, ← h3]
    exact inner_le_lambdaMax_mul_norm_sq hS.posSemidef hr u
  set μ_N := Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde
  have hmgf : ∀ s : ℝ, 0 ≤ s → s < 1 / 2 →
      Integrable (fun υs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ∑ j : Fin N, ‖υs j‖ ^ 2))) μ_N ∧
      ∫ υs : Fin N → EuclideanSpace ℝ (Fin n),
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ∑ j : Fin N, ‖υs j‖ ^ 2)) ∂μ_N ≤
        (1 - 2 * s) ^ (-((N * r : ℕ) : ℝ) / 2) := by
    intro s hs0 hs1
    obtain ⟨hint1, heq1⟩ := integrable_and_integral_exp_mul_sq_gaussianReal hs1
    set μ_r := Measure.pi fun _ : Fin r ↦ ProbabilityTheory.gaussianReal 0 1
    have hint_r : Integrable (fun w : Fin r → ℝ ↦ Real.exp (s * ∑ i : Fin r, (w i) ^ 2)) μ_r := by
      have heq : (fun w : Fin r → ℝ ↦ Real.exp (s * ∑ i : Fin r, (w i) ^ 2)) =
          (fun w : Fin r → ℝ ↦ ∏ i : Fin r, Real.exp (s * (w i) ^ 2)) := by
        funext w; rw [Finset.mul_sum, Real.exp_sum]
      rw [heq]; exact Integrable.fintype_prod (fun _ : Fin r ↦ hint1)
    have hint_r_val : ∫ w : Fin r → ℝ, Real.exp (s * ∑ i : Fin r, (w i) ^ 2) ∂μ_r =
        (1 - 2 * s) ^ (-(r : ℝ) / 2) := by
      have heq : (fun w : Fin r → ℝ ↦ Real.exp (s * ∑ i : Fin r, (w i) ^ 2)) =
          (fun w : Fin r → ℝ ↦ ∏ i : Fin r, Real.exp (s * (w i) ^ 2)) := by
        funext w; rw [Finset.mul_sum, Real.exp_sum]
      have hpi := integral_fintype_prod_eq_pow (ι := Fin r)
        (f := fun x : ℝ ↦ Real.exp (s * x ^ 2)) (μ := ProbabilityTheory.gaussianReal 0 1)
      rw [heq, show μ_r = Measure.pi fun _ : Fin r ↦ ProbabilityTheory.gaussianReal 0 1 from rfl,
        hpi, Fintype.card_fin, heq1, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    have hcont_f : Continuous (fun υ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2))) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul (continuous_norm.pow 2)))
    have hdom : ∀ w : Fin r → ℝ,
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖g w‖ ^ 2)) ≤
          Real.exp (s * ∑ i : Fin r, (w i) ^ 2) := fun w ↦ by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs0)
      have := mul_le_mul_of_nonneg_left (hnorm_g w) (inv_nonneg.mpr (le_of_lt hlam_pos))
      rwa [inv_mul_cancel_left₀ (ne_of_gt hlam_pos)] at this
    have hint_comp : Integrable (fun w : Fin r → ℝ ↦
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖g w‖ ^ 2))) μ_r := by
      refine Integrable.mono' hint_r (hcont_f.comp hg_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      exact hdom w
    have hint_one : Integrable (fun υ : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2))) (noiseMeasure P S_tilde) := by
      rw [hnoise_eq]
      exact (integrable_map_measure hcont_f.aestronglyMeasurable
        hg_cont.measurable.aemeasurable).mpr hint_comp
    have hint_one_le : ∫ υ : EuclideanSpace ℝ (Fin n),
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2)) ∂(noiseMeasure P S_tilde) ≤
        (1 - 2 * s) ^ (-(r : ℝ) / 2) := by
      rw [hnoise_eq, integral_map hg_cont.measurable.aemeasurable hcont_f.aestronglyMeasurable,
        ← hint_r_val]
      exact integral_mono hint_comp hint_r hdom
    have hprod : (fun υs : Fin N → EuclideanSpace ℝ (Fin n) ↦
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ∑ j : Fin N, ‖υs j‖ ^ 2))) =
        (fun υs : Fin N → EuclideanSpace ℝ (Fin n) ↦
          ∏ j : Fin N, Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υs j‖ ^ 2))) := by
      funext υs; rw [Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
    rw [hprod]
    refine ⟨Integrable.fintype_prod (fun _ : Fin N ↦ hint_one), ?_⟩
    have hpi := integral_fintype_prod_eq_pow (ι := Fin N)
      (f := fun υ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2)))
      (μ := noiseMeasure P S_tilde)
    rw [show μ_N = Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde from rfl,
      hpi, Fintype.card_fin]
    have hnn_int : 0 ≤ ∫ υ : EuclideanSpace ℝ (Fin n),
        Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2)) ∂(noiseMeasure P S_tilde) :=
      integral_nonneg fun _ ↦ le_of_lt (Real.exp_pos _)
    calc (∫ υ, Real.exp (s * ((lambdaMax S_tilde)⁻¹ * ‖υ‖ ^ 2)) ∂(noiseMeasure P S_tilde)) ^ N
        ≤ ((1 - 2 * s) ^ (-(r : ℝ) / 2)) ^ N := pow_le_pow_left₀ hnn_int hint_one_le N
      _ = (1 - 2 * s) ^ (-((N * r : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1; push_cast; ring
  have htail := laurent_massart_from_mgf (Nat.mul_pos hN hr) hmgf (u := t ^ 2 / 2) (by positivity)
  rw [show -(t ^ 2 / 2) = -(t ^ 2) / 2 by ring] at htail
  have hsub : {υs : Fin N → EuclideanSpace ℝ (Fin n) |
      Real.sqrt (lambdaMax S_tilde) * (Real.sqrt ((N * r : ℕ) : ℝ) + t) <
        Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2)} ⊆
      {υs : Fin N → EuclideanSpace ℝ (Fin n) |
        ((N * r : ℕ) : ℝ) + 2 * Real.sqrt (((N * r : ℕ) : ℝ) * (t ^ 2 / 2)) + 2 * (t ^ 2 / 2) ≤
          (lambdaMax S_tilde)⁻¹ * ∑ j : Fin N, ‖υs j‖ ^ 2} := by
    intro υs hυs
    dsimp only [Set.mem_ofPred_eq] at hυs ⊢
    have hnn : 0 ≤ ∑ j : Fin N, ‖υs j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : lambdaMax S_tilde * (Real.sqrt ((N * r : ℕ) : ℝ) + t) ^ 2 ≤
        ∑ j : Fin N, ‖υs j‖ ^ 2 := by
      have h1 : (Real.sqrt (lambdaMax S_tilde) * (Real.sqrt ((N * r : ℕ) : ℝ) + t)) ^ 2 ≤
          (Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hυs) 2
      rwa [mul_pow, Real.sq_sqrt (le_of_lt hlam_pos), Real.sq_sqrt hnn] at h1
    have hdiv : (Real.sqrt ((N * r : ℕ) : ℝ) + t) ^ 2 ≤
        (lambdaMax S_tilde)⁻¹ * ∑ j : Fin N, ‖υs j‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hlam_pos))
      rwa [inv_mul_cancel_left₀ (ne_of_gt hlam_pos)] at this
    have hcross : Real.sqrt (((N * r : ℕ) : ℝ) * (t ^ 2 / 2)) ≤
        Real.sqrt ((N * r : ℕ) : ℝ) * t := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_left (div_le_self ht h1) (Real.sqrt_nonneg _)
    have hsd : (Real.sqrt ((N * r : ℕ) : ℝ)) ^ 2 = ((N * r : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hexp : (Real.sqrt ((N * r : ℕ) : ℝ) + t) ^ 2 =
        ((N * r : ℕ) : ℝ) + 2 * (Real.sqrt ((N * r : ℕ) : ℝ) * t) + t ^ 2 := by
      rw [add_sq, hsd]; ring
    linarith
  exact le_trans (measureReal_mono hsub (measure_ne_top _ _)) htail

end Concentration

/-! ### 3. Theorem 3.11 (`thm:recovery_pointwise_NN`, Repaired) -/

section Theorem3_11

private lemma toEuclideanLin_mul_apply_nn {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis _,
    LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma isClosed_convexTangentCone_nn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed (convexTangentCone C x) := by
  rw [convexTangentCone_def]; exact isClosed_closure

private lemma convexTangentCone_smul_mem_nn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {x z : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) (hz : z ∈ convexTangentCone C x) :
    t • z ∈ convexTangentCone C x := by
  rw [convexTangentCone_def] at hz ⊢
  set S : Set (EuclideanSpace ℝ (Fin n)) := {w | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ C, w = s • (y - x)}
  have hmaps : (fun w : EuclideanSpace ℝ (Fin n) ↦ t • w) '' S ⊆ S := by
    rintro _ ⟨w, ⟨s, hs, y, hy, rfl⟩, rfl⟩
    exact ⟨t * s, mul_nonneg ht hs, y, hy, by rw [mul_smul]⟩
  exact closure_mono hmaps
    (image_closure_subset_closure_image (continuous_const_smul t) ⟨z, hz, rfl⟩)

private lemma contraction_factor_lt_one_nn {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 1 ≤ κ)
    (hcond : L ≤ 1 ∨ κ < (1 - L ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) :
    0 ≤ L * Real.sqrt (1 - κ⁻¹ ^ 2) ∧ L * Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκinv_sq_pos : 0 < κ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hκ_pos)
  have hκinv_le : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  have h1sub_nn : 0 ≤ 1 - κ⁻¹ ^ 2 := by
    have : κ⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hκ_pos)) hκinv_le 2
    linarith
  have hsqrt_lt : Real.sqrt (1 - κ⁻¹ ^ 2) < 1 := calc
    Real.sqrt (1 - κ⁻¹ ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1sub_nn (by linarith)
    _ = 1 := Real.sqrt_one
  refine ⟨mul_nonneg hL0 (Real.sqrt_nonneg _), ?_⟩
  rcases hcond with hL1 | hκlt
  · calc L * Real.sqrt (1 - κ⁻¹ ^ 2)
        ≤ 1 * Real.sqrt (1 - κ⁻¹ ^ 2) := mul_le_mul_of_nonneg_right hL1 (Real.sqrt_nonneg _)
      _ < 1 := by linarith
  · by_cases hL1 : L ≤ 1
    · calc L * Real.sqrt (1 - κ⁻¹ ^ 2)
          ≤ 1 * Real.sqrt (1 - κ⁻¹ ^ 2) := mul_le_mul_of_nonneg_right hL1 (Real.sqrt_nonneg _)
        _ < 1 := by linarith
    · push Not at hL1
      have hL_pos : 0 < L := lt_trans zero_lt_one hL1
      have hLinv : L ^ (-(2 : ℝ)) = (L ^ 2)⁻¹ := by
        rw [Real.rpow_neg (le_of_lt hL_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hLsq_gt : 1 < L ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ < L ^ 2 := pow_lt_pow_left₀ hL1 zero_le_one (by norm_num)
      have hbase_pos : 0 < 1 - L ^ (-(2 : ℝ)) := by
        rw [hLinv, sub_pos, inv_lt_one_iff₀]; right; exact hLsq_gt
      have hrhs_sq : ((1 - L ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - L ^ (-(2 : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
        norm_num; exact Real.rpow_neg_one _
      have hκsq_lt : κ ^ 2 < (1 - L ^ (-(2 : ℝ)))⁻¹ := by
        rw [← hrhs_sq]; exact pow_lt_pow_left₀ hκlt (le_of_lt hκ_pos) (by norm_num)
      have hinv_gt : 1 - L ^ (-(2 : ℝ)) < κ⁻¹ ^ 2 := by
        rw [inv_pow]
        have := (inv_lt_inv₀ (inv_pos.mpr hbase_pos) (sq_pos_of_pos hκ_pos)).mpr hκsq_lt
        rwa [inv_inv] at this
      have h1sub_lt : 1 - κ⁻¹ ^ 2 < (L ^ 2)⁻¹ := by rw [← hLinv]; linarith
      have hprod_sq : (L * Real.sqrt (1 - κ⁻¹ ^ 2)) ^ 2 < 1 := by
        rw [mul_pow, Real.sq_sqrt h1sub_nn]
        have := mul_lt_mul_of_pos_left h1sub_lt (sq_pos_of_pos hL_pos)
        rwa [mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hL_pos))] at this
      have hprod_nn : 0 ≤ L * Real.sqrt (1 - κ⁻¹ ^ 2) := mul_nonneg hL0 (Real.sqrt_nonneg _)
      calc L * Real.sqrt (1 - κ⁻¹ ^ 2)
          = Real.sqrt ((L * Real.sqrt (1 - κ⁻¹ ^ 2)) ^ 2) := (Real.sqrt_sq hprod_nn).symm
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (sq_nonneg _) hprod_sq
        _ = 1 := Real.sqrt_one

private lemma nn_singVal_setup {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hBA : (B * A).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)} {L_DN : ℝ} (hL_DN : 0 ≤ L_DN)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) :
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    0 ≤ γ ∧
    (∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ L_DN * ρ ∧ L_DN * ρ < 1 := by
  obtain ⟨hpos, hle_max, hκ1⟩ := conicalMinSingVal_pos_of_restricted_injectivity hBA
    (isClosed_convexTangentCone_nn _ _) hK_ne h_inj
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one_nn hL_DN hκ1 hcond
  exact ⟨inv_nonneg.mpr (le_of_lt hmax),
    fun z hz ↦ norm_sub_gamma_mul_le_of_conicalMinSingVal hBA
      (fun _ ht _ hw ↦ convexTangentCone_smul_mem_nn (le_of_lt ht) hw) hpos hmax hz,
    hq0, hq1⟩

private lemma nn_rayleigh_setup {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hBA : (B * A).PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)} {L_DN : ℝ} (hL_DN : 0 ≤ L_DN)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ))) :
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let ρ := Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    0 ≤ γ ∧
    (∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖) ∧
    0 ≤ L_DN * ρ ∧ L_DN * ρ < 1 := by
  obtain ⟨hpos, hle_max, hκ1⟩ := conicalMinRayleigh_pos_of_restricted_injectivity hBA
    (isClosed_convexTangentCone_nn _ _) hK_ne h_inj
  have hmax : 0 < lambdaMax (B * A) := lt_of_lt_of_le hpos hle_max
  obtain ⟨hq0, hq1⟩ := contraction_factor_lt_one_nn hL_DN hκ1 hcond
  exact ⟨inv_nonneg.mpr (mul_nonneg (le_trans zero_le_one hκ1) (le_of_lt hmax)),
    fun z hz ↦ norm_sub_gamma_mul_le_of_conicalMinRayleigh hBA
      (fun _ ht _ hw ↦ convexTangentCone_smul_mem_nn (le_of_lt ht) hw) hpos hmax hz,
    hq0, hq1⟩

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  calc Real.sqrt (a + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)

/-- Deterministic empirical-risk-minimizer denoiser error estimate (`main.tex` L1351–1364):
if `D_N` is `L_DN`-Lipschitz and attains empirical denoising loss at most that of an
`L_Dε`-Lipschitz `ε`-approximant `D_ε` of the identity on `{xs i}`, then
`‖D_N x - x‖ ≤ (L_DN + √2 L_Dε) √(∑ ‖υ_j‖^2) + √(2 N) ε + (1 + L_DN) dist(x, {xs_j})`. -/
theorem nn_denoiser_error_bound {n N : ℕ} [NeZero N]
    {D_N D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε)
    (hDN_lip : ∀ u v, ‖D_N u - D_N v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    {xs υs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hDε_approx : ∀ i, ‖D_ε (xs i) - xs i‖ ≤ ε)
    (hDN_opt : ∑ j : Fin N, ‖D_N (xs j + υs j) - xs j‖ ^ 2 ≤
      ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖D_N x - x‖ ≤
      (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
        Real.sqrt (2 * (N : ℝ)) * ε +
        (1 + L_DN) * Metric.infDist x (Set.range xs) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos N))
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin N ↦ ‖x - xs j‖) hne
  have hdist_eq : ‖x - xs i‖ = Metric.infDist x (Set.range xs) := by
    apply le_antisymm
    · refine (Metric.le_infDist ⟨xs i, Set.mem_range_self i⟩).mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [dist_eq_norm]
      exact hi_min j (Finset.mem_univ j)
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
  have htri1 : ‖D_N x - x‖ ≤
      ‖D_N x - D_N (xs i + υs i)‖ + ‖D_N (xs i + υs i) - xs i‖ + ‖xs i - x‖ := by
    have h1 := norm_add_le (D_N x - D_N (xs i + υs i)) (D_N (xs i + υs i) - xs i)
    have h2 := norm_add_le (D_N x - xs i) (xs i - x)
    simp only [sub_add_sub_cancel] at h1 h2
    linarith
  have hlip_i : ‖D_N x - D_N (xs i + υs i)‖ ≤ L_DN * (‖x - xs i‖ + ‖υs i‖) := by
    refine le_trans (hDN_lip x (xs i + υs i)) (mul_le_mul_of_nonneg_left ?_ hL_DN)
    have hsub : x - (xs i + υs i) = (x - xs i) + (-υs i) := by abel
    rw [hsub]
    simpa [norm_neg] using norm_add_le (x - xs i) (-υs i)
  have hυ_i : ‖υs i‖ ≤ Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (υs i))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j : Fin N ↦ ‖υs j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  have hloss_i : ‖D_N (xs i + υs i) - xs i‖ ≤
      Real.sqrt (∑ j : Fin N, ‖D_N (xs j + υs j) - xs j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j : Fin N ↦ ‖D_N (xs j + υs j) - xs j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hloss_ub : ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2 ≤
      2 * (L_Dε ^ 2 * ∑ j : Fin N, ‖υs j‖ ^ 2 + (N : ℝ) * ε ^ 2) := by
    have hterm : ∀ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2 ≤
        2 * (L_Dε ^ 2 * ‖υs j‖ ^ 2 + ε ^ 2) := fun j ↦ by
      have h1 : ‖D_ε (xs j + υs j) - xs j‖ ≤
          ‖D_ε (xs j + υs j) - D_ε (xs j)‖ + ‖D_ε (xs j) - xs j‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (D_ε (xs j + υs j) - D_ε (xs j)) (D_ε (xs j) - xs j)
      have h2 : ‖D_ε (xs j + υs j) - D_ε (xs j)‖ ≤ L_Dε * ‖υs j‖ := by
        simpa [add_sub_cancel_left] using hDε_lip (xs j + υs j) (xs j)
      have h3 : ‖D_ε (xs j) - xs j‖ ≤ ε := hDε_approx j
      have h4 : ‖D_ε (xs j + υs j) - xs j‖ ≤ L_Dε * ‖υs j‖ + ε := by linarith
      have h5 : ‖D_ε (xs j + υs j) - xs j‖ ^ 2 ≤ (L_Dε * ‖υs j‖ + ε) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h6 : (L_Dε * ‖υs j‖ + ε) ^ 2 ≤ 2 * (L_Dε ^ 2 * ‖υs j‖ ^ 2 + ε ^ 2) := by
        nlinarith [sq_nonneg (L_Dε * ‖υs j‖ - ε)]
      exact le_trans h5 h6
    calc ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2
        ≤ ∑ j : Fin N, 2 * (L_Dε ^ 2 * ‖υs j‖ ^ 2 + ε ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (L_Dε ^ 2 * ∑ j : Fin N, ‖υs j‖ ^ 2 + (N : ℝ) * ε ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt_loss : Real.sqrt (∑ j : Fin N, ‖D_N (xs j + υs j) - xs j‖ ^ 2) ≤
      Real.sqrt 2 * L_Dε * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
        Real.sqrt (2 * (N : ℝ)) * ε := by
    have hsum_nn : 0 ≤ ∑ j : Fin N, ‖υs j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := Real.sqrt_le_sqrt (le_trans hDN_opt hloss_ub)
    rw [show 2 * (L_Dε ^ 2 * ∑ j : Fin N, ‖υs j‖ ^ 2 + (N : ℝ) * ε ^ 2) =
        2 * L_Dε ^ 2 * ∑ j : Fin N, ‖υs j‖ ^ 2 + 2 * (N : ℝ) * ε ^ 2 by ring] at h1
    refine le_trans h1 (le_trans (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)) ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hL_Dε,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε]
  have hsym : ‖xs i - x‖ = ‖x - xs i‖ := norm_sub_rev (xs i) x
  rw [hdist_eq] at hsym hlip_i
  have hmul_υ := mul_le_mul_of_nonneg_left hυ_i hL_DN
  linarith

/-- Deterministic PnP-FBS recovery bound for an empirical-risk-minimizing neural network denoiser
with sharp `q ^ k` initial-error decay (`main.tex` L1348–1364). -/
theorem nn_pnp_deterministic_bound {n m N : ℕ} [NeZero N]
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {D_N D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε γ ρ : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hDN_lip : ∀ u v, ‖D_N u - D_N v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    {xs υs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hDε_approx : ∀ i, ‖D_ε (xs i) - xs i‖ ≤ ε)
    (hDN_opt : ∑ j : Fin N, ‖D_N (xs j + υs j) - xs j‖ ^ 2 ≤
      ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {x x₀ : EuclideanSpace ℝ (Fin n)} {e : EuclideanSpace ℝ (Fin m)}
    (hiter_K : ∀ k : ℕ, pnpIterate D_N A B γ (A.toEuclideanLin x + e) x₀ k - x ∈ K)
    (hcontract : ∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ L_DN * ρ) (hq1 : L_DN * ρ < 1) (k : ℕ) :
    let q := L_DN * ρ
    let y := A.toEuclideanLin x + e
    ‖pnpIterate D_N A B γ y x₀ k - x‖ ≤
      q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
        (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
          (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
          Real.sqrt (2 * (N : ℝ)) * ε +
          (1 + L_DN) * Metric.infDist x (Set.range xs)) := by
  set q := L_DN * ρ
  set y := A.toEuclideanLin x + e
  have hstep : ∀ j : ℕ, ‖pnpIterate D_N A B γ y x₀ (j + 1) - x‖ ≤
      q * ‖pnpIterate D_N A B γ y x₀ j - x‖ +
        (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ + ‖D_N x - x‖) := by
    intro j
    set xj := pnpIterate D_N A B γ y x₀ j
    have harg : xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj) - x =
        ((xj - x) - γ • (B * A).toEuclideanLin (xj - x)) + γ • B.toEuclideanLin e := by
      have h1 : y - A.toEuclideanLin xj = e - A.toEuclideanLin (xj - x) := by
        simp only [y, map_sub]; abel
      rw [h1, map_sub, smul_sub, ← toEuclideanLin_mul_apply_nn]; abel
    have htri : ‖D_N (xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj)) - x‖ ≤
        ‖D_N (xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj)) - D_N x‖ + ‖D_N x - x‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (D_N (xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj)) - D_N x) (D_N x - x)
    have hlip := hDN_lip (xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj)) x
    have hnorm_arg : ‖xj + γ • B.toEuclideanLin (y - A.toEuclideanLin xj) - x‖ ≤
        ρ * ‖xj - x‖ + γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ := by
      rw [harg]
      have hc := hcontract (xj - x) (hiter_K j)
      have hBe : ‖γ • B.toEuclideanLin e‖ ≤
          γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap B.toEuclideanLin).le_opNorm e) hγ
      exact le_trans (norm_add_le _ _) (add_le_add hc hBe)
    rw [pnpIterate_succ, pnpStep_apply]
    have hmul := mul_le_mul_of_nonneg_left hnorm_arg hL_DN
    linarith
  have hgeom := geometric_iter_bound (a := fun j ↦ ‖pnpIterate D_N A B γ y x₀ j - x‖)
    hq0 hq1 hstep k
  rw [pnpIterate_zero] at hgeom
  have hden := nn_denoiser_error_bound hL_DN hL_Dε hε hDN_lip hDε_lip hDε_approx hDN_opt x
  have hcoef_nn : 0 ≤ (1 - q ^ k) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hmul := mul_le_mul_of_nonneg_left (show
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ + ‖D_N x - x‖ ≤
      L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
        (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
        Real.sqrt (2 * (N : ℝ)) * ε +
        (1 + L_DN) * Metric.infDist x (Set.range xs) by linarith) hcoef_nn
  linarith

private lemma noise_good_event_prob {n r N : ℕ} [NeZero N] (hr : 0 < r)
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) :
    1 - (N : ℝ) ^ (-2 : ℝ) ≤
      (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
        {υs : Fin N → EuclideanSpace ℝ (Fin n) |
          Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) ≤
            (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
              Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)} := by
  have : IsProbabilityMeasure (noiseMeasure P S_tilde) := isProbabilityMeasure_noiseMeasure
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg hN_ge1
  have hlam_pos : 0 < lambdaMax S_tilde :=
    lt_of_lt_of_le (lambdaMin_pos hS hr) (lambdaMin_le_lambdaMax hS.posSemidef hr)
  set t : ℝ := Real.sqrt (4 * Real.log N)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have htail := noise_sample_norm_tail hr hN_pos hP hS ht_nn
  have hexp : Real.exp (-(t ^ 2) / 2) = (N : ℝ) ^ (-2 : ℝ) := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.log N),
      show -(4 * Real.log N) / 2 = Real.log N * (-2 : ℝ) by ring,
      ← Real.rpow_def_of_pos hN_rpos]
  rw [hexp] at htail
  have hfactor : Real.sqrt (lambdaMax S_tilde) * (Real.sqrt ((N * r : ℕ) : ℝ) + t) =
      (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) := by
    rw [Nat.cast_mul, Real.sqrt_div (by positivity),
      show lambdaMax S_tilde * (N : ℝ) * r = lambdaMax S_tilde * ((N : ℝ) * r) by ring,
      Real.sqrt_mul (le_of_lt hlam_pos)]
    have hNr_pos : 0 < Real.sqrt ((N : ℝ) * r) := Real.sqrt_pos.mpr (mul_pos hN_rpos hr_rpos)
    field_simp [ne_of_gt hNr_pos]
    ring
  set E : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    {υs | Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) ≤
      (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)}
  have hcont : Continuous (fun υs : Fin N → EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2)) := by fun_prop
  have hE_meas : MeasurableSet E := (isClosed_le hcont continuous_const).measurableSet
  have hcompl_eq : Eᶜ = {υs : Fin N → EuclideanSpace ℝ (Fin n) |
      Real.sqrt (lambdaMax S_tilde) * (Real.sqrt ((N * r : ℕ) : ℝ) + t) <
        Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2)} := by
    ext υs; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hfactor]
  have hcomp := measureReal_compl (μ := Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde) hE_meas
  rw [show (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real Set.univ = 1 by
    simp [Measure.real], hcompl_eq] at hcomp
  linarith

private lemma recovery_pointwise_NN_part1_core {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hNoise : NoiseCovModel P S_Υ)
    {D_N : (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε γ ρ : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hDN_lip : ∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hDε_approx : ∀ i, ‖D_ε (xs i) - xs i‖ ≤ ε)
    (hDN_opt : ∀ υs, ∑ j : Fin N, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
      ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {x x₀ : EuclideanSpace ℝ (Fin n)} {e : EuclideanSpace ℝ (Fin m)}
    (hiter_K : ∀ υs (k : ℕ), pnpIterate (D_N υs) A B γ (A.toEuclideanLin x + e) x₀ k - x ∈ K)
    (hcontract : ∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ L_DN * ρ) (hq1 : L_DN * ρ < 1) :
    let S_tilde := reducedCov P S_Υ
    let q := L_DN * ρ
    let y := A.toEuclideanLin x + e
    let E : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
      {υs | ∀ k : ℕ,
        let C := L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
          (L_DN + Real.sqrt 2 * L_Dε) *
            (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
            Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
          (1 + L_DN) * Metric.infDist x (Set.range xs) +
          Real.sqrt (2 * (N : ℝ)) * ε
        ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
          q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) * C}
    1 - (N : ℝ) ^ (-2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real E := by
  obtain ⟨hr, hP, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have : IsProbabilityMeasure (noiseMeasure P (reducedCov P S_Υ)) :=
    isProbabilityMeasure_noiseMeasure
  refine le_trans (noise_good_event_prob hr hP hS) (measureReal_mono ?_ (measure_ne_top _ _))
  intro υs hυs k
  have hdet := nn_pnp_deterministic_bound hL_DN hL_Dε hε hγ (hDN_lip υs) hDε_lip
    hDε_approx (hDN_opt υs) (hiter_K υs) hcontract hq0 hq1 k
  have hcoef_nn : 0 ≤ (1 - (L_DN * ρ) ^ k) / (1 - L_DN * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hL_nn : 0 ≤ L_DN + Real.sqrt 2 * L_Dε := by positivity
  have hnoise_mul : (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) ≤
      (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hυs hL_nn
  have hmul := mul_le_mul_of_nonneg_left (show
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
      Real.sqrt (2 * (N : ℝ)) * ε + (1 + L_DN) * Metric.infDist x (Set.range xs) ≤
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) +
      (1 + L_DN) * Metric.infDist x (Set.range xs) +
      Real.sqrt (2 * (N : ℝ)) * ε by linarith) hcoef_nn
  dsimp only at hdet ⊢
  linarith

/-- Theorem 3.11 Part 1 (`thm:recovery_pointwise_NN`, `eq:rcvbndNNptw1`, Repair (a) with exact
conical singular value `conicalCondNum`, step size `γ = (lambdaMax (B * A))⁻¹`, sharp `q ^ k`
decay, and Erratum E6 tangent-cone invariance hypothesis `hiter_K`, which holds e.g. when
`x₀ ∈ convexHull ℝ μ.support` and `∀ υs z, D_N υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_part1_singVal {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    {D_N : (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)))
    (hDN_lip : ∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hDε_approx : ∀ i, ‖D_ε (xs i) - xs i‖ ≤ ε)
    (hDN_opt : ∀ υs, ∑ j : Fin N, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
      ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    (e : EuclideanSpace ℝ (Fin m))
    (hiter_K : ∀ υs (k : ℕ),
      pnpIterate (D_N υs) A B (lambdaMax (B * A))⁻¹ (A.toEuclideanLin x + e) x₀ k - x ∈
        convexTangentCone (convexHull ℝ μ.support) x) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let q := L_DN * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧
      1 - (N : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
          {υs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                  (L_DN + Real.sqrt 2 * L_Dε) *
                    (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                    Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
                  (1 + L_DN) * Metric.infDist x (Set.range xs) +
                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_singVal_setup hBA hL_DN hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, recovery_pointwise_NN_part1_core hNoise hL_DN hL_Dε hε hγ
    hDN_lip hDε_lip hDε_approx hDN_opt hiter_K hcontract hq0 hq1⟩

/-- Theorem 3.11 Part 1 (`thm:recovery_pointwise_NN`, `eq:rcvbndNNptw1`, Repair (b) with conical
Rayleigh condition number `conicalCondNumRE`, the paper's exact step size
`γ = (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹`, sharp `q ^ k` decay, and Erratum E6
tangent-cone invariance hypothesis `hiter_K` (implied e.g. when `x₀ ∈ convexHull ℝ μ.support`
and `∀ υs z, D_N υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_part1_rayleigh {n r m N : ℕ} [NeZero N]
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hNoise : NoiseCovModel P S_Υ) (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    {D_N : (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)))
    (hDN_lip : ∀ υs u v, ‖D_N υs u - D_N υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    {xs : Fin N → EuclideanSpace ℝ (Fin n)}
    (hDε_approx : ∀ i, ‖D_ε (xs i) - xs i‖ ≤ ε)
    (hDN_opt : ∀ υs, ∑ j : Fin N, ‖D_N υs (xs j + υs j) - xs j‖ ^ 2 ≤
      ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    (e : EuclideanSpace ℝ (Fin m))
    (hiter_K : ∀ υs (k : ℕ),
      pnpIterate (D_N υs) A B
        (conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) *
          lambdaMax (B * A))⁻¹
        (A.toEuclideanLin x + e) x₀ k - x ∈
        convexTangentCone (convexHull ℝ μ.support) x) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let q := L_DN * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧
      1 - (N : ℝ) ^ (-2 : ℝ) ≤
        (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde).real
          {υs : Fin N → EuclideanSpace ℝ (Fin n) | ∀ k : ℕ,
            ‖pnpIterate (D_N υs) A B γ y x₀ k - x‖ ≤
              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                  (L_DN + Real.sqrt 2 * L_Dε) *
                    (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
                    Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
                  (1 + L_DN) * Metric.infDist x (Set.range xs) +
                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_rayleigh_setup hBA hL_DN hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, recovery_pointwise_NN_part1_core hNoise hL_DN hL_Dε hε hγ
    hDN_lip hDε_lip hDε_approx hDN_opt hiter_K hcontract hq0 hq1⟩

private lemma prod_real_ge_one_sub_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {A : Set Ω₁} {B : Set Ω₂} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 1 - a ≤ μ₁.real A) (hB : 1 - b ≤ μ₂.real B) :
    1 - (a + b) ≤ (μ₁.prod μ₂).real (A ×ˢ B) := by
  have hprod : (μ₁.prod μ₂).real (A ×ˢ B) = μ₁.real A * μ₂.real B := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  rw [hprod]
  by_cases hab : 1 ≤ a + b
  · exact le_trans (by linarith) (mul_nonneg measureReal_nonneg measureReal_nonneg)
  · push Not at hab
    have h1a : 0 ≤ 1 - a := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    calc 1 - (a + b)
        ≤ (1 - a) * (1 - b) := by nlinarith
      _ ≤ μ₁.real A * μ₂.real B :=
          mul_le_mul hA hB h1b (le_trans h1a hA)

private lemma recovery_pointwise_NN_part2_core {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx_supp : x ∈ μ.support)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    {D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε γ ρ : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hDN_lip : ∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    (hDε_approx : ∀ z ∈ μ.support, ‖D_ε z - z‖ ≤ ε)
    (hDN_opt : ∀ N xs υs, (∀ i, xs i ∈ μ.support) →
      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
        ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {e : EuclideanSpace ℝ (Fin m)}
    (hiter_K : ∀ N xs υs (k : ℕ),
      pnpIterate (D_N N xs υs) A B γ (A.toEuclideanLin x + e) x₀ k - x ∈ K)
    (hcontract : ∀ z ∈ K, ‖z - γ • (B * A).toEuclideanLin z‖ ≤ ρ * ‖z‖)
    (hq0 : 0 ≤ L_DN * ρ) (hq1 : L_DN * ρ < 1)
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support)) :
    let S_tilde := reducedCov P S_Υ
    let q := L_DN * ρ
    let y := A.toEuclideanLin x + e
    ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      let μ_joint := (Measure.pi fun _ : Fin N ↦ μ).prod
        (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)
      let E : Set ((Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin n))) :=
        {p | ∀ k : ℕ,
          let C := L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
            (L_DN + Real.sqrt 2 * L_Dε) *
              (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
              Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r) +
            (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) +
            Real.sqrt (2 * (N : ℝ)) * ε
          ‖pnpIterate (D_N N p.1 p.2) A B γ y x₀ k - x‖ ≤
            q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) * C}
      1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤ μ_joint.real E := by
  obtain ⟨hr, hP, _, _, hS⟩ := (noiseCovModel_iff P S_Υ).mp hNoise
  have : IsProbabilityMeasure (noiseMeasure P (reducedCov P S_Υ)) :=
    isProbabilityMeasure_noiseMeasure
  obtain ⟨K₁, hK₁, K₂, hK₂, hprob⟩ :=
    max_dist_empirical_high_prob hP hr hX hV hc hcS hδ₀ hdens hreg
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hprob 2 two_pos
  refine ⟨K₁, hK₁, K₂, hK₂, N₀, hN₀_pos, fun N _ hN ↦ ?_⟩
  have hX_ev := hN₀ N hN
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at hX_ev
  have hΥ_ev := noise_good_event_prob (N := N) hr hP hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hprod_lb := prod_real_ge_one_sub_add
    (mul_nonneg (le_of_lt hK₂) (le_of_lt (Real.rpow_pos_of_pos hN_pos _)))
    (le_of_lt (Real.rpow_pos_of_pos hN_pos _)) hX_ev hΥ_ev
  rw [show K₂ * (N : ℝ) ^ (-2 : ℝ) + (N : ℝ) ^ (-2 : ℝ) = (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) by ring]
    at hprod_lb
  refine le_trans hprod_lb (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ⟨xs, υs⟩ ⟨⟨hxs_supp, hdist⟩, hυs⟩ k
  have hdet := nn_pnp_deterministic_bound hL_DN hL_Dε hε hγ (hDN_lip N xs υs) hDε_lip
    (fun i ↦ hDε_approx (xs i) (hxs_supp i)) (hDN_opt N xs υs hxs_supp)
    (hiter_K N xs υs) hcontract hq0 hq1 k
  have hdist_x := hdist x hx_supp
  have hcoef_nn : 0 ≤ (1 - (L_DN * ρ) ^ k) / (1 - L_DN * ρ) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 (le_of_lt hq1))) (sub_nonneg.mpr (le_of_lt hq1))
  have hnoise_mul : (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) ≤
      (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hυs (by positivity)
  have hdist_mul : (1 + L_DN) * Metric.infDist x (Set.range xs) ≤
      (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hdist_x (by linarith : 0 ≤ 1 + L_DN)
    linarith
  have hmul := mul_le_mul_of_nonneg_left (show
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2 * L_Dε) * Real.sqrt (∑ j : Fin N, ‖υs j‖ ^ 2) +
      Real.sqrt (2 * (N : ℝ)) * ε + (1 + L_DN) * Metric.infDist x (Set.range xs) ≤
    L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
      (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax (reducedCov P S_Υ) * (N : ℝ) * r) +
      (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) * (Real.log N / N) ^ (1 / (r : ℝ)) +
      Real.sqrt (2 * (N : ℝ)) * ε by linarith) hcoef_nn
  dsimp only at hdet ⊢
  linarith

/-- Theorem 3.11 Part 2 (`thm:recovery_pointwise_NN`, `eq:rcvbndNNptw2`, repaired with `q ^ k`
and Ahlfors local volume regularity, Repair (a): exact conical singular value `conicalCondNum`,
step size `γ = (lambdaMax (B * A))⁻¹`, and Erratum E6 tangent-cone invariance hypothesis
`hiter_K`, which holds e.g. when `x₀ ∈ convexHull ℝ μ.support` and
`∀ N xs υs z, D_N N xs υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_part2_singVal {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx_supp : x ∈ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    {D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)))
    (hDN_lip : ∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    (hDε_approx : ∀ z ∈ μ.support, ‖D_ε z - z‖ ≤ ε)
    (hDN_opt : ∀ N xs υs, (∀ i, xs i ∈ μ.support) →
      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
        ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support))
    (e : EuclideanSpace ℝ (Fin m))
    (hiter_K : ∀ N xs υs (k : ℕ),
      pnpIterate (D_N N xs υs) A B (lambdaMax (B * A))⁻¹ (A.toEuclideanLin x + e) x₀ k - x ∈
        convexTangentCone (convexHull ℝ μ.support) x) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (lambdaMax (B * A))⁻¹
    let q := L_DN * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      let noiseErr := (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)
      1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤
        ((Measure.pi fun _ : Fin N ↦ μ).prod
          (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)).real
          {p | ∀ k : ℕ,
            ‖pnpIterate (D_N N p.1 p.2) A B γ y x₀ k - x‖ ≤
              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                  noiseErr +
                  (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                    (Real.log N / N) ^ (1 / (r : ℝ)) +
                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_singVal_setup hBA hL_DN hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, recovery_pointwise_NN_part2_core hX hNoise hV hx_supp
    hL_DN hL_Dε hε hγ hDN_lip hDε_lip hDε_approx hDN_opt hiter_K hcontract hq0 hq1
    hc hcS hδ₀ hdens hreg⟩

/-- Theorem 3.11 Part 2 (`thm:recovery_pointwise_NN`, `eq:rcvbndNNptw2`, repaired with `q ^ k`
and Ahlfors local volume regularity, Repair (b): conical Rayleigh condition number
`conicalCondNumRE`, step size `γ = (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹`, and
Erratum E6 tangent-cone invariance hypothesis `hiter_K`, which holds e.g. when
`x₀ ∈ convexHull ℝ μ.support` and `∀ N xs υs z, D_N N xs υs z ∈ convexHull ℝ μ.support`). -/
theorem recovery_pointwise_NN_part2_rayleigh {n r m : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_Υ : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (hNoise : NoiseCovModel P S_Υ) (hV : SupportedInV P μ)
    (hBA : (B * A).PosSemidef)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx_supp : x ∈ μ.support)
    (hK_ne : (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty)
    (h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
      (B * A).toEuclideanLin z = 0 → z = 0)
    {D_N : ∀ (N : ℕ), (Fin N → EuclideanSpace ℝ (Fin n)) → (Fin N → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D_ε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_DN L_Dε ε : ℝ} (hL_DN : 0 ≤ L_DN) (hL_Dε : 0 ≤ L_Dε) (hε : 0 ≤ ε)
    (hcond : L_DN ≤ 1 ∨
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)))
    (hDN_lip : ∀ N xs υs u v, ‖D_N N xs υs u - D_N N xs υs v‖ ≤ L_DN * ‖u - v‖)
    (hDε_lip : ∀ u v, ‖D_ε u - D_ε v‖ ≤ L_Dε * ‖u - v‖)
    (hDε_approx : ∀ z ∈ μ.support, ‖D_ε z - z‖ ≤ ε)
    (hDN_opt : ∀ N xs υs, (∀ i, xs i ∈ μ.support) →
      ∑ j : Fin N, ‖D_N N xs υs (xs j + υs j) - xs j‖ ^ 2 ≤
        ∑ j : Fin N, ‖D_ε (xs j + υs j) - xs j‖ ^ 2)
    {c c_S δ₀ : ℝ} (hc : 0 < c) (hcS : 0 < c_S) (hδ₀ : 0 < δ₀)
    (hdens : ∀ U : Set (EuclideanSpace ℝ (Fin r)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal c * volume U ≤ μ.map Pᵀ.toEuclideanLin U)
    (hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ENNReal.ofReal c_S * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support))
    (e : EuclideanSpace ℝ (Fin m))
    (hiter_K : ∀ N xs υs (k : ℕ),
      pnpIterate (D_N N xs υs) A B
        (conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) *
          lambdaMax (B * A))⁻¹
        (A.toEuclideanLin x + e) x₀ k - x ∈
        convexTangentCone (convexHull ℝ μ.support) x) :
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x
    let γ := (conicalCondNumRE (B * A) K * lambdaMax (B * A))⁻¹
    let q := L_DN * Real.sqrt (1 - (conicalCondNumRE (B * A) K)⁻¹ ^ 2)
    let y := A.toEuclideanLin x + e
    (0 ≤ q ∧ q < 1) ∧ ∃ K₁ > 0, ∃ K₂ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      let noiseErr := (L_DN + Real.sqrt 2 * L_Dε) *
        (1 + Real.sqrt (4 * Real.log N / ((N : ℝ) * r))) *
        Real.sqrt (lambdaMax S_tilde * (N : ℝ) * r)
      1 - (K₂ + 1) * (N : ℝ) ^ (-2 : ℝ) ≤
        ((Measure.pi fun _ : Fin N ↦ μ).prod
          (Measure.pi fun _ : Fin N ↦ noiseMeasure P S_tilde)).real
          {p | ∀ k : ℕ,
            ‖pnpIterate (D_N N p.1 p.2) A B γ y x₀ k - x‖ ≤
              q ^ k * ‖x₀ - x‖ + (1 - q ^ k) / (1 - q) *
                (L_DN * γ * ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖e‖ +
                  noiseErr +
                  (1 + L_DN) * K₁ * (3 : ℝ) ^ (1 / (r : ℝ)) *
                    (Real.log N / N) ^ (1 / (r : ℝ)) +
                  Real.sqrt (2 * (N : ℝ)) * ε)} := by
  obtain ⟨hγ, hcontract, hq0, hq1⟩ := nn_rayleigh_setup hBA hL_DN hK_ne h_inj hcond
  exact ⟨⟨hq0, hq1⟩, recovery_pointwise_NN_part2_core hX hNoise hV hx_supp
    hL_DN hL_Dε hε hγ hDN_lip hDε_lip hDε_approx hDN_opt hiter_K hcontract hq0 hq1
    hc hcS hδ₀ hdens hreg⟩

end Theorem3_11

end

end Papers.arxiv_2607_29525

end
