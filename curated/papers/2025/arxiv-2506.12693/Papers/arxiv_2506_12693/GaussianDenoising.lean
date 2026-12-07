module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2506_12693.Defs

import Mathlib.Probability.Moments.SubGaussian

/-!
# Compression-Based Maximum Likelihood Denoising under Additive White Gaussian Noise

This module formalizes the non-asymptotic reconstruction guarantee for compression-based maximum
likelihood (ML) denoising under additive white Gaussian noise (AWGN) from Section 3 and Appendix
A.2 of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Additive white Gaussian noise observation model** (`awgnObs`) and the root-mean-square
   error bound expression (`awgnErrorBound`).
2. **Finite-codebook Gaussian concentration and Theorem 1**
   (`div_sqrt_norm_sub_le_awgnErrorBound_of_inner_le`,
   `measureReal_awgnErrorBound_ge_one_sub_card_mul`, `awgn_denoising_error_bound`,
   `awgnDenoiser_error_bound`): non-asymptotic high-probability upper bound
   \[
     \frac{1}{\sqrt{n}} \|x - \hat{x}\|_2 \le
       \sqrt{\delta} + 2 \sigma_z \sqrt{\frac{(2 \ln 2) R}{n}} (1 + 2\sqrt{\eta})
   \]
   with probability strictly exceeding $1 - 2^{-\eta R + 2}$ for any lossy compression code
   operating at rate $R$ and per-symbol distortion $\delta$.
3. **Canonical product Gaussian space instantiation** (`awgnProductMeasure`,
   `isProbabilityMeasure_awgnProductMeasure`, `iIndepFun_eval_awgnProductMeasure`,
   `hasLaw_eval_awgnProductMeasure`, `awgnDenoiser_error_bound_productMeasure`).

## Main declarations

* `Papers.arxiv_2506_12693.awgnObs`, `Papers.arxiv_2506_12693.awgnObs_def`,
  `Papers.arxiv_2506_12693.awgnObs_apply`, `Papers.arxiv_2506_12693.awgnObs_sub_self`: AWGN
  observation model $y(\omega) = x + z(\omega)$.
* `Papers.arxiv_2506_12693.awgnErrorBound`, `Papers.arxiv_2506_12693.awgnErrorBound_def`:
  root-mean-square error bound expression.
* `Papers.arxiv_2506_12693.div_sqrt_norm_sub_le_awgnErrorBound_of_inner_le`,
  `Papers.arxiv_2506_12693.measureReal_awgnErrorBound_ge_one_sub_card_mul`: deterministic and
  probabilistic finite-codebook concentration reductions.
* `Papers.arxiv_2506_12693.awgn_denoising_error_bound`,
  `Papers.arxiv_2506_12693.awgnDenoiser_error_bound`: non-asymptotic AWGN compression-based ML
  denoising bound.
* `Papers.arxiv_2506_12693.awgnProductMeasure`,
  `Papers.arxiv_2506_12693.awgnDenoiser_error_bound_productMeasure`: canonical $n$-dimensional
  product Gaussian probability measure $\mathcal{N}(0, \sigma_z^2 I_n)$ and unconditional
  specialization.

## Source correspondence

* Section 3, Theorem 1 (`thm:1`, `main.tex` lines 290–296) and Appendix A.2
  (`sec:additive-noise-recovery`, `main.tex` lines 959–1043):
  `awgnObs`, `awgnErrorBound`, `div_sqrt_norm_sub_le_awgnErrorBound_of_inner_le`,
  `measureReal_awgnErrorBound_ge_one_sub_card_mul`, `awgn_denoising_error_bound`,
  `awgnDenoiser_error_bound`, `awgnProductMeasure`, `awgnDenoiser_error_bound_productMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Nat NNReal ProbabilityTheory

noncomputable section

/-! ### 1. Additive white Gaussian noise observation model and error bound expression -/

/-- Noisy observation vector $y(\omega) = x + z(\omega) \in \mathbb{R}^n$ of a clean signal
$x \in \mathbb{R}^n$ corrupted by additive noise
$z : \mathrm{Fin}\, n \to \Omega \to \mathbb{R}$. -/
def awgnObs {n : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  x + WithLp.toLp 2 (fun i ↦ z i ω)

/-- Definitional expansion of `awgnObs`. -/
theorem awgnObs_def {n : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ) (ω : Ω) :
    awgnObs x z ω = x + WithLp.toLp 2 (fun i ↦ z i ω) := rfl

/-- Coordinatewise evaluation of `awgnObs`. -/
@[simp, grind =]
theorem awgnObs_apply {n : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ) (ω : Ω) (i : Fin n) :
    awgnObs x z ω i = x i + z i ω := rfl

/-- Subtracting the clean signal $x$ from `awgnObs x z ω` recovers the noise vector $z(\omega)$. -/
@[simp, grind =]
theorem awgnObs_sub_self {n : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Ω → ℝ) (ω : Ω) :
    awgnObs x z ω - x = WithLp.toLp 2 (fun i ↦ z i ω) :=
  add_sub_cancel_left x (WithLp.toLp 2 (fun i ↦ z i ω))

/-- Non-asymptotic upper bound on the root-mean-square AWGN compression-based denoising error
$\frac{1}{\sqrt{n}} \|x - \hat{x}\|_2$:
$\sqrt{\delta} + 2 \sigma_z \sqrt{\frac{(2 \ln 2) R}{n}} (1 + 2 \sqrt{\eta})$. -/
def awgnErrorBound (n : ℕ) (δ σ_z R η : ℝ) : ℝ :=
  Real.sqrt δ + 2 * σ_z * Real.sqrt ((2 * Real.log 2) * R / (n : ℝ)) * (1 + 2 * Real.sqrt η)

/-- Definitional expansion of `awgnErrorBound`. -/
theorem awgnErrorBound_def (n : ℕ) (δ σ_z R η : ℝ) :
    awgnErrorBound n δ σ_z R η =
      Real.sqrt δ +
        2 * σ_z * Real.sqrt ((2 * Real.log 2) * R / (n : ℝ)) * (1 + 2 * Real.sqrt η) := rfl

/-! ### 2. Deterministic and probabilistic concentration lemmas -/

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) : HasSubgaussianMGF X v μ := by
  refine (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp ?_
  rw [hX.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

private lemma coe_sum_sq_mul {ι : Type*} (a : ι → ℝ) (v : ι → ℝ≥0) (s : Finset ι) :
    ((∑ k ∈ s, ⟨(a k) ^ 2, sq_nonneg _⟩ * v k : ℝ≥0) : ℝ) =
      ∑ k ∈ s, (a k) ^ 2 * (v k : ℝ) := by
  push_cast; rfl

private lemma hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {v : ι → ℝ≥0}
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) μ) (a : ι → ℝ) (s : Finset ι) :
    HasSubgaussianMGF (fun ω ↦ ∑ k ∈ s, a k * X k ω)
      (∑ k ∈ s, ⟨(a k) ^ 2, sq_nonneg _⟩ * v k) μ := by
  have hindep_mul : iIndepFun (fun k ω ↦ a k * X k ω) μ :=
    hindep.comp (fun k x ↦ a k * x) (fun k ↦ measurable_const.mul measurable_id)
  exact HasSubgaussianMGF.sum_of_iIndepFun hindep_mul
    (fun k _ ↦ (hasSubgaussianMGF_of_hasLaw_gaussianReal_zero (hX k)).const_mul (a k))

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF Y c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  have hset : {ω | ε ≤ |Y ω|} = {ω | ε ≤ Y ω} ∪ {ω | ε ≤ -Y ω} := by ext ω; simp [le_abs]
  rw [hset]
  calc
    μ.real ({ω | ε ≤ Y ω} ∪ {ω | ε ≤ -Y ω})
      ≤ μ.real {ω | ε ≤ Y ω} + μ.real {ω | ε ≤ -Y ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) + Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (h.measure_ge_le hε) (h.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by ring

private lemma ae_sum_mul_eq_zero_of_hasLaw_gaussianReal_of_sum_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {v : ι → ℝ≥0}
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 (v k)) μ) (a : ι → ℝ) (s : Finset ι)
    (hzero : ∑ k ∈ s, (a k) ^ 2 * (v k : ℝ) = 0) :
    (fun ω ↦ ∑ k ∈ s, a k * X k ω) =ᵐ[μ] 0 := by
  have hproxy_zero : (∑ k ∈ s, ⟨(a k) ^ 2, sq_nonneg _⟩ * v k : ℝ≥0) = 0 :=
    NNReal.eq ((coe_sum_sq_mul a v s).trans hzero)
  have hsub0 : HasSubgaussianMGF (fun ω ↦ ∑ k ∈ s, a k * X k ω) 0 μ :=
    hproxy_zero ▸ hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal hindep hX a s
  exact hsub0.ae_eq_zero_of_hasSubgaussianMGF_zero

private lemma inner_toLp_eq_sum {n : ℕ} {Ω : Type*} (z : Fin n → Ω → ℝ) (ω : Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ = ∑ j : Fin n, v j * z j ω := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Deterministic reduction on the uniform inner-product concentration event: if every codeword
$c_i = \mathrm{decode}(i)$ satisfies $|\langle z(\omega), c_i - x\rangle| \le t_1 \|c_i - x\|_2$
with $t_1 = \sigma_z \sqrt{(2 \ln 2) R} (1 + 2\sqrt{\eta})$, then any AWGN compression-based
denoiser output $\hat{x}$ for $y(\omega) = x + z(\omega)$ satisfies
$\frac{1}{\sqrt{n}} \|x - \hat{x}\|_2 \le
\mathrm{awgnErrorBound}\, n\, \delta\, \sigma_z\, R\, \eta$. -/
theorem div_sqrt_norm_sub_le_awgnErrorBound_of_inner_le
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} {Ω : Type*}
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) {σ_z η : ℝ} (hσ : 0 ≤ σ_z)
    (z : Fin n → Ω → ℝ) (ω : Ω) {xhat : EuclideanSpace ℝ (Fin n)}
    (hxhat : IsAWGNDenoiser C (awgnObs x z ω) xhat)
    (hconc : ∀ i : C.Index,
      |⟪WithLp.toLp 2 (fun j ↦ z j ω), C.decode i - x⟫_ℝ| ≤
        (σ_z * Real.sqrt ((2 * Real.log 2) * C.rate) * (1 + 2 * Real.sqrt η)) *
          ‖C.decode i - x‖) :
    (1 / Real.sqrt (n : ℝ)) * ‖x - xhat‖ ≤
      awgnErrorBound n C.distortion σ_z C.rate η := by
  let t₁ : ℝ := σ_z * Real.sqrt ((2 * Real.log 2) * C.rate) * (1 + 2 * Real.sqrt η)
  have ht₁_nn : 0 ≤ t₁ := by positivity
  rcases hxhat.1 with ⟨i_hat, hi_hat⟩
  have hmin : ‖xhat - awgnObs x z ω‖ ^ 2 ≤ ‖C.nearestCodeword x - awgnObs x z ω‖ ^ 2 := by
    rw [norm_sub_rev xhat, norm_sub_rev (C.nearestCodeword x)]
    exact hxhat.2 (C.nearestCodeword x) (C.nearestCodeword_mem_codebook x)
  have hproj := norm_sub_sq_le_of_norm_sub_sq_le x hmin
  rw [awgnObs_sub_self] at hproj
  have h1 : |⟪WithLp.toLp 2 (fun j ↦ z j ω), xhat - x⟫_ℝ| ≤ t₁ * ‖xhat - x‖ := by
    rw [← hi_hat]; exact hconc i_hat
  have h2 : |⟪WithLp.toLp 2 (fun j ↦ z j ω), C.nearestCodeword x - x⟫_ℝ| ≤
      t₁ * ‖C.nearestCodeword x - x‖ := hconc (C.nearestCodewordIndex x)
  have hquad : ‖xhat - x‖ ^ 2 ≤
      ‖C.nearestCodeword x - x‖ ^ 2 + 2 * t₁ * ‖xhat - x‖ +
        2 * t₁ * ‖C.nearestCodeword x - x‖ := by linarith
  have hnorm_le : ‖xhat - x‖ ≤ ‖C.nearestCodeword x - x‖ + 2 * t₁ :=
    norm_le_of_sq_le_symm (norm_nonneg _) ht₁_nn hquad
  have hnear : ‖C.nearestCodeword x - x‖ ≤ Real.sqrt ((n : ℝ) * C.distortion) := by
    rw [norm_sub_rev]; exact C.norm_sub_nearestCodeword_le_sqrt hx
  have htotal : ‖x - xhat‖ ≤ Real.sqrt ((n : ℝ) * C.distortion) + 2 * t₁ := by
    rw [norm_sub_rev]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  calc
    (1 / Real.sqrt (n : ℝ)) * ‖x - xhat‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (Real.sqrt ((n : ℝ) * C.distortion) + 2 * t₁) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = ((1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) * Real.sqrt C.distortion +
          2 * σ_z * (Real.sqrt ((2 * Real.log 2) * C.rate) / Real.sqrt (n : ℝ)) *
            (1 + 2 * Real.sqrt η) := by
        rw [Real.sqrt_mul hn_pos.le]; dsimp [t₁]; ring
    _ = awgnErrorBound n C.distortion σ_z C.rate η := by
        unfold awgnErrorBound
        rw [← Real.sqrt_div (mul_nonneg (by positivity) C.rate_nonneg),
          one_div_mul_cancel hsqrt_n_pos.ne', one_mul]

private lemma measureReal_inner_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ_z R η : ℝ} (hσ : 0 ≤ σ_z) (hR : 0 ≤ R)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    (v : EuclideanSpace ℝ (Fin n)) :
    let t₁ := σ_z * Real.sqrt ((2 * Real.log 2) * R) * (1 + 2 * Real.sqrt η)
    P.real {ω | t₁ * ‖v‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ|} ≤
      2 * (2 : ℝ) ^ (-R * (1 + 2 * Real.sqrt η) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  intro t₁
  have hexp_pos : 0 < 2 * (2 : ℝ) ^ (-R * (1 + 2 * Real.sqrt η) ^ 2) := by positivity
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    have hset : {ω | t₁ * ‖v‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ|} = ∅ := by ext ω; simp [hv0]
    rw [hset, measureReal_empty]
    exact hexp_pos.le
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  by_cases hσ0 : σ_z = 0
  · have ht₁0 : t₁ = 0 := by simp [t₁, hσ0]
    have hsum_zero :
        ∑ j ∈ (Finset.univ : Finset (Fin n)), (v j) ^ 2 * ((⟨σ_z ^ 2, sq_nonneg σ_z⟩ : ℝ≥0) : ℝ) =
          0 := by simp [hσ0]
    have hae :=
      ae_sum_mul_eq_zero_of_hasLaw_gaussianReal_of_sum_eq_zero hindep hz
        (fun j ↦ v j) Finset.univ hsum_zero
    have hnull : P {ω | t₁ * ‖v‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, ht₁0, zero_mul, inner_toLp_eq_sum] at hω
      intro hzero
      change ∑ k : Fin n, v k * z k ω = 0 at hzero
      simp [hzero] at hω
    simp only [Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hσ_pos : 0 < σ_z := lt_of_le_of_ne hσ (Ne.symm hσ0)
  have ht_nn : 0 ≤ t₁ * ‖v‖ := by positivity
  have hsubG :=
    hasSubgaussianMGF_sum_mul_of_hasLaw_gaussianReal hindep hz (fun j ↦ v j) Finset.univ
  have hcoe_c :
      ((∑ k ∈ (Finset.univ : Finset (Fin n)),
        ⟨(v k) ^ 2, sq_nonneg _⟩ * ⟨σ_z ^ 2, sq_nonneg σ_z⟩ : ℝ≥0) : ℝ) =
        ‖v‖ ^ 2 * σ_z ^ 2 := by
    rw [coe_sum_sq_mul (fun j : Fin n ↦ v j) (fun _ ↦ ⟨σ_z ^ 2, sq_nonneg σ_z⟩) Finset.univ]
    change ∑ k : Fin n, (v k) ^ 2 * σ_z ^ 2 = ‖v‖ ^ 2 * σ_z ^ 2
    rw [← Finset.sum_mul, ← norm_sq_eq_sum]
  have hsub :
      {ω | t₁ * ‖v‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ|} ⊆
        {ω | t₁ * ‖v‖ ≤ |∑ j ∈ (Finset.univ : Finset (Fin n)), v j * z j ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, inner_toLp_eq_sum] at hω ⊢
    exact hω.le
  calc
    P.real {ω | t₁ * ‖v‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), v⟫_ℝ|}
      ≤ P.real {ω | t₁ * ‖v‖ ≤ |∑ j ∈ (Finset.univ : Finset (Fin n)), v j * z j ω|} :=
        measureReal_mono hsub
    _ ≤ 2 * Real.exp (-(t₁ * ‖v‖) ^ 2 / (2 * (‖v‖ ^ 2 * σ_z ^ 2))) := by
        have htail := measureReal_abs_ge_le_of_hasSubgaussianMGF hsubG ht_nn
        rwa [hcoe_c] at htail
    _ = 2 * (2 : ℝ) ^ (-R * (1 + 2 * Real.sqrt η) ^ 2) := by
        congr 1
        rw [Real.rpow_def_of_pos zero_lt_two]
        congr 1
        have hsq : Real.sqrt ((2 * Real.log 2) * R) ^ 2 = (2 * Real.log 2) * R :=
          Real.sq_sqrt (mul_nonneg (by positivity) hR)
        have hv_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
        have hσ_ne : σ_z ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
        calc
          -(t₁ * ‖v‖) ^ 2 / (2 * (‖v‖ ^ 2 * σ_z ^ 2))
            = -(σ_z ^ 2 * Real.sqrt ((2 * Real.log 2) * R) ^ 2 *
                (1 + 2 * Real.sqrt η) ^ 2 * ‖v‖ ^ 2) / (2 * (‖v‖ ^ 2 * σ_z ^ 2)) := by
              dsimp [t₁]; ring
          _ = -((2 * Real.log 2) * R * (1 + 2 * Real.sqrt η) ^ 2) / 2 := by
              rw [hsq]; field_simp [hv_ne, hσ_ne]
          _ = Real.log 2 * (-R * (1 + 2 * Real.sqrt η) ^ 2) := by ring

/-- Master finite-codebook AWGN concentration bound: for any lossy compression code $C$, signal
$x \in Q$, and compression-based AWGN denoiser $\hat{x}$, the event
$\frac{1}{\sqrt{n}} \|x - \hat{x}(\omega)\|_2 \le
\mathrm{awgnErrorBound}\, n\, C.\mathrm{distortion}\, \sigma_z\, C.\mathrm{rate}\, \eta$ holds with
probability at least $1 - 2 |C.\mathrm{Index}| \cdot 2^{-C.\mathrm{rate} (1 + 2\sqrt{\eta})^2}$. -/
theorem measureReal_awgnErrorBound_ge_one_sub_card_mul
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) {σ_z : ℝ} (η : ℝ) (hσ : 0 ≤ σ_z)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsAWGNDenoiser C (awgnObs x z ω) (xhat ω)) :
    1 - 2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) ≤
      P.real {ω | (1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖ ≤
        awgnErrorBound n C.distortion σ_z C.rate η} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let t₁ : ℝ := σ_z * Real.sqrt ((2 * Real.log 2) * C.rate) * (1 + 2 * Real.sqrt η)
  let B : C.Index → Set Ω := fun i ↦
    {ω | t₁ * ‖C.decode i - x‖ < |⟪WithLp.toLp 2 (fun j ↦ z j ω), C.decode i - x⟫_ℝ|}
  let E : Set Ω := (⋃ i ∈ (Finset.univ : Finset C.Index), B i)ᶜ
  let S : Set Ω :=
    {ω | (1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖ ≤ awgnErrorBound n C.distortion σ_z C.rate η}
  have hES : E ⊆ S := by
    intro ω hω
    simp only [E, B, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      not_exists, not_lt, Set.mem_ofPred_eq] at hω
    exact div_sqrt_norm_sub_le_awgnErrorBound_of_inner_le hn hx C hσ z ω (hxhat ω) hω
  have hunion :
      P.real (⋃ i ∈ (Finset.univ : Finset C.Index), B i) ≤
        2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) := by
    calc
      P.real (⋃ i ∈ (Finset.univ : Finset C.Index), B i)
        ≤ ∑ i ∈ (Finset.univ : Finset C.Index), P.real (B i) :=
          measureReal_biUnion_finset_le Finset.univ B
      _ ≤ ∑ _i ∈ (Finset.univ : Finset C.Index),
            2 * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            measureReal_inner_gt_le hσ C.rate_nonneg hindep hz (C.decode i - x)
      _ = 2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hprob : 1 ≤ P.real E + P.real (⋃ i ∈ (Finset.univ : Finset C.Index), B i) := by
    have huniv : E ∪ (⋃ i ∈ (Finset.univ : Finset C.Index), B i) = Set.univ :=
      Set.compl_union_self _
    calc
      (1 : ℝ) = P.real Set.univ := by simp
      _ = P.real (E ∪ (⋃ i ∈ (Finset.univ : Finset C.Index), B i)) := by rw [huniv]
      _ ≤ P.real E + P.real (⋃ i ∈ (Finset.univ : Finset C.Index), B i) :=
          measureReal_union_le _ _
  have hE_le : P.real E ≤ P.real S := measureReal_mono hES
  linarith

/-- Non-asymptotic high-probability error bound for AWGN compression-based ML denoising:
let $x \in Q \subseteq \mathbb{R}^n$ ($n > 0$) and let $C$ be a lossy compression code for $Q$
operating at rate $R$ and per-symbol distortion $\delta$. Under additive white Gaussian noise
$y(\omega) = x + z(\omega)$ with independent coordinates $z_j \sim \mathcal{N}(0, \sigma_z^2)$
($\sigma_z \ge 0$, $\eta \ge 0$), any compression-based AWGN ML denoiser output
$\hat{x}(\omega) \in \arg\min_{c \in \mathcal{C}} \|y(\omega) - c\|_2^2$ satisfies
\[
  \frac{1}{\sqrt{n}} \|x - \hat{x}(\omega)\|_2 \le
    \sqrt{\delta} + 2 \sigma_z \sqrt{\frac{(2 \ln 2) R}{n}} (1 + 2 \sqrt{\eta})
\]
with probability strictly larger than $1 - 2^{-\eta R + 2}$. -/
theorem awgn_denoising_error_bound
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : 0 ≤ η)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsAWGNDenoiser C (awgnObs x z ω) (xhat ω)) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      P.real {ω | (1 / Real.sqrt (n : ℝ)) * ‖x - xhat ω‖ ≤
        awgnErrorBound n C.distortion σ_z C.rate η} := by
  have hmaster :=
    measureReal_awgnErrorBound_ge_one_sub_card_mul hn hx C η hσ hindep hz hxhat
  have hexp_le : -C.rate * (1 + 2 * Real.sqrt η) ^ 2 ≤ -C.rate + -η * C.rate := by
    have hsq_eta : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
    have hsqrt_nn : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have h1 : 1 + η ≤ (1 + 2 * Real.sqrt η) ^ 2 := by nlinarith
    nlinarith [C.rate_nonneg]
  have hrpow_le :
      (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) ≤
        (2 : ℝ) ^ (-C.rate) * (2 : ℝ) ^ (-η * C.rate) := by
    rw [← Real.rpow_add zero_lt_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  have hcard_mul : (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate) ≤ 1 := by
    calc
      (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate)
        ≤ (2 : ℝ) ^ C.rate * (2 : ℝ) ^ (-C.rate) :=
          mul_le_mul_of_nonneg_right C.card_le (by positivity)
      _ = 1 := by rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  have hprod_le :
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2) ≤
        2 * (2 : ℝ) ^ (-η * C.rate) := by
    calc
      2 * (Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate * (1 + 2 * Real.sqrt η) ^ 2)
        ≤ 2 * (Fintype.card C.Index : ℝ) * ((2 : ℝ) ^ (-C.rate) * (2 : ℝ) ^ (-η * C.rate)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 2 * ((Fintype.card C.Index : ℝ) * (2 : ℝ) ^ (-C.rate)) *
            (2 : ℝ) ^ (-η * C.rate) := by ring
      _ ≤ 2 * 1 * (2 : ℝ) ^ (-η * C.rate) := by gcongr
      _ = 2 * (2 : ℝ) ^ (-η * C.rate) := by ring
  have htwo_lt_four :
      2 * (2 : ℝ) ^ (-η * C.rate) < (2 : ℝ) ^ (-η * C.rate + 2) := by
    rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    have hpos : 0 < (2 : ℝ) ^ (-η * C.rate) := Real.rpow_pos_of_pos zero_lt_two _
    linarith
  linarith

/-- Specialization of `awgn_denoising_error_bound` to the concrete nearest-codeword AWGN denoiser
`C.awgnDenoiser`. -/
theorem awgnDenoiser_error_bound
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : 0 ≤ η)
    {z : Fin n → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ j : Fin n, HasLaw (z j) (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) P) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      P.real {ω | (1 / Real.sqrt (n : ℝ)) * ‖x - C.awgnDenoiser (awgnObs x z ω)‖ ≤
        awgnErrorBound n C.distortion σ_z C.rate η} :=
  awgn_denoising_error_bound hn hx C hσ hη hindep hz fun ω ↦
    C.isAWGNDenoiser_awgnDenoiser (awgnObs x z ω)

/-! ### 3. Canonical product Gaussian probability space instantiation -/

/-- Canonical $n$-dimensional product Gaussian probability measure $\mathcal{N}(0, \sigma_z^2 I_n)$
on $\mathrm{Fin}\, n \to \mathbb{R}$. -/
def awgnProductMeasure (n : ℕ) (σ_z : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩

/-- Definitional expansion of `awgnProductMeasure`. -/
theorem awgnProductMeasure_def (n : ℕ) (σ_z : ℝ) :
    awgnProductMeasure n σ_z =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩ :=
  rfl

/-- `awgnProductMeasure n σ_z` is a probability measure. -/
instance isProbabilityMeasure_awgnProductMeasure (n : ℕ) (σ_z : ℝ) :
    IsProbabilityMeasure (awgnProductMeasure n σ_z) :=
  @Measure.pi.instIsProbabilityMeasure (Fin n) _ _ _
    (fun _ : Fin n ↦ gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩)
    (fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩)

/-- The coordinate projections $\omega \mapsto \omega_j$ are mutually independent under
`awgnProductMeasure n σ_z`. -/
theorem iIndepFun_eval_awgnProductMeasure (n : ℕ) (σ_z : ℝ) :
    iIndepFun (fun (j : Fin n) (ω : Fin n → ℝ) ↦ ω j) (awgnProductMeasure n σ_z) := by
  have hprob : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩
  simpa [awgnProductMeasure] using
    (@iIndepFun_pi (Fin n) _ (fun _ ↦ ℝ) _
      (fun _ : Fin n ↦ gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) hprob
      (fun _ ↦ ℝ) _ (fun _ ↦ id) (fun _ ↦ aemeasurable_id))

/-- Each coordinate projection $\omega \mapsto \omega_j$ has law $\mathcal{N}(0, \sigma_z^2)$ under
`awgnProductMeasure n σ_z`. -/
theorem hasLaw_eval_awgnProductMeasure (n : ℕ) (σ_z : ℝ) (j : Fin n) :
    HasLaw (fun (ω : Fin n → ℝ) ↦ ω j)
      (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) (awgnProductMeasure n σ_z) := by
  have hprob : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩
  exact ⟨(measurable_pi_apply j).aemeasurable,
    (@MeasureTheory.measurePreserving_eval (Fin n) (fun _ ↦ ℝ) _ _
      (fun _ : Fin n ↦ gaussianReal 0 ⟨σ_z ^ 2, sq_nonneg σ_z⟩) hprob j).map_eq⟩

/-- Unconditional product-space instantiation of `awgnDenoiser_error_bound` on
$(\mathrm{Fin}\, n \to \mathbb{R}, \mathrm{awgnProductMeasure}\, n\, \sigma_z)$. -/
theorem awgnDenoiser_error_bound_productMeasure
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) {σ_z η : ℝ} (hσ : 0 ≤ σ_z) (hη : 0 ≤ η) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      (awgnProductMeasure n σ_z).real {ω |
        (1 / Real.sqrt (n : ℝ)) *
          ‖x - C.awgnDenoiser (awgnObs x (fun j ω ↦ ω j) ω)‖ ≤
          awgnErrorBound n C.distortion σ_z C.rate η} :=
  awgnDenoiser_error_bound hn hx C hσ hη
    (iIndepFun_eval_awgnProductMeasure n σ_z)
    (hasLaw_eval_awgnProductMeasure n σ_z)

end

end Papers.arxiv_2506_12693

end
