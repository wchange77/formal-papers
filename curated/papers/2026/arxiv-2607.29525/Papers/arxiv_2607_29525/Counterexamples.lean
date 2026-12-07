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

public import Papers.arxiv_2607_29525.Asymptotics
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.MMSEProperties
public import Papers.arxiv_2607_29525.NeuralNetworkRecovery
public import Papers.arxiv_2607_29525.PointwiseRecovery

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counterexamples to Paper Errata and Joint Standing-Hypothesis Non-Vacuity

This module formalizes concrete counterexamples witnessing all five source discrepancies in Wolf,
Fadili, Guo, and He (arXiv:2607.29525), together with a joint non-vacuity witness for the
standing assumptions:

1. **E1 (`counterexample_conical_singVal_paper_step`)**: Sharpness failure of the paper's step
   size `γ = (κ(M; K) λ_max(M))⁻¹` for the conical contraction lemma (`main.tex:1120-1123`),
   with `M = diag(0, 1)`, `v₀ = (√3/2, 1/2)`, `K = ℝ_+ v₀`, giving `13/16 > 3/4`.
2. **E2 (`counterexample_q_pow_succ_at_zero`)**: Failure of the `q ^ (k + 1)` decay exponent at
   `k = 0` (`main.tex:371, 476, 511, 568, 576`) for a concrete two-point PnP-FBS instance
   satisfying all standing and theorem hypotheses with `0 < q < 1`.
3. **E3 (`counterexample_ahlfors_parabolic_cusp`)**: Failure of Lemma 5.3's ball-measure lower
   bound (`main.tex:574, 1134-1140`) without an Ahlfors local volume regularity hypothesis, on the
   parabolic cusp `{0 ≤ x ≤ 1, 0 ≤ y ≤ x^2}` with uniform density lower bound `3`.
4. **E4 (`counterexample_anisotropic_lambda_not_euclidean_monotone`,
   `counterexample_singular_lambda_nonmonotone`)**: Failure of Euclidean monotonicity for the
   anisotropic weighted limit denoiser (`main.tex:1590-1605`) in both positive-definite and
   explicit normalized-precision singular limit regimes (`S_k → 0`, `Λ_k → diag(1, 0)`).
5. **E5 (`counterexample_nn_non_strict_cond_eq_one`)**: Necessity of strict inequality in the neural
   network condition-number bound (`main.tex:566, 572`): equality yields `q = 1`.
6. **Non-vacuity (`joint_standing_assumptions_nonvacuous`)**: A concrete, non-degenerate, genuinely
   expansive (`M^2 / λ_min = 10/9 > 1`) instance on `(n = 3, r = 2, m = 2)` satisfying all
   standing assumptions, Assumption (A-7'), conical contraction bounds, uniform density lower bound,
   and Ahlfors local volume regularity simultaneously.
-/

public section

namespace Papers.arxiv_2607_29525

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

/-! ### Private Matrix, Norm, and Support Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma toEuclideanLin_diagonal_apply {n : ℕ} (d : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((Matrix.diagonal d).toEuclideanLin u) i = d i * u i := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.diagonal]

private lemma inner_diagonal_toEuclideanLin_self {n : ℕ} (d : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪(Matrix.diagonal d).toEuclideanLin u, u⟫ = ∑ i : Fin n, d i * (u i) ^ 2 := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_diagonal_apply]; ring

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma two_point_prob_isProbabilityMeasure
    {n : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma two_point_prob_support {n : ℕ} (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁).support =
      {x₀, x₁} := by
  set μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hclosed : IsClosed ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin n))) :=
    ({x₀, x₁} : Set _).toFinite.isClosed
  refine Set.Subset.antisymm (fun x hx ↦ by_contra fun hnot ↦
      (Measure.notMem_support_iff_exists.mpr
        ⟨{x₀, x₁}ᶜ, hclosed.isOpen_compl.mem_nhds hnot, by simp [μ]⟩) hx) fun x hx ↦ ?_
  by_contra hnot
  obtain ⟨U, hU_nhds, hμU⟩ := Measure.notMem_support_iff_exists.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hball_pt : ∀ y : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) • Measure.dirac y (Metric.ball y ε) :=
    fun y ↦ by simp [Metric.mem_ball_self hε]
  have hle : (1 / 2 : ℝ≥0∞) ≤ μ (Metric.ball x ε) := by
    rcases hx with rfl | rfl
    · exact le_trans (hball_pt x) (by dsimp [μ]; exact le_self_add)
    · exact le_trans (hball_pt x) (by dsimp [μ]; exact le_add_self)
  have hμ_pos : 0 < μ U := lt_of_lt_of_le (by norm_num) (le_trans hle (measure_mono hball))
  rw [hμU] at hμ_pos; exact lt_irrefl 0 hμ_pos

private lemma lambdaMax_diagonal_fin2 {a b : ℝ} (ha : a ≤ b) :
    lambdaMax (Matrix.diagonal ![a, b]) = b := by
  let M := Matrix.diagonal ![a, b]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp [e₁]
  have he₁_quad : ⟪M.toEuclideanLin e₁, e₁⟫ = b := by
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]; simp [e₁]
  have hub : ∀ x ∈ {⟪M.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1)},
      x ≤ b := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := mul_le_mul_of_nonneg_right ha (sq_nonneg (u 0))
    have hb_eq : b = b * (u 0) ^ 2 + b * (u 1) ^ 2 := by rw [← mul_add, hsq, mul_one]
    linarith
  rw [lambdaMax_def]
  exact le_antisymm (csSup_le ⟨b, e₁, he₁_norm, he₁_quad⟩ hub)
    (le_csSup ⟨b, hub⟩ ⟨e₁, he₁_norm, he₁_quad⟩)

private lemma lambdaMax_diagonal_fin2_left {a b : ℝ} (hb : b ≤ a) :
    lambdaMax (Matrix.diagonal ![a, b]) = a := by
  let M := Matrix.diagonal ![a, b]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp [e₀]
  have he₀_quad : ⟪M.toEuclideanLin e₀, e₀⟫ = a := by
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]; simp [e₀]
  have hub : ∀ x ∈ {⟪M.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1)},
      x ≤ a := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := mul_le_mul_of_nonneg_right hb (sq_nonneg (u 1))
    have ha_eq : a = a * (u 0) ^ 2 + a * (u 1) ^ 2 := by rw [← mul_add, hsq, mul_one]
    linarith
  rw [lambdaMax_def]
  exact le_antisymm (csSup_le ⟨a, e₀, he₀_norm, he₀_quad⟩ hub)
    (le_csSup ⟨a, hub⟩ ⟨e₀, he₀_norm, he₀_quad⟩)

private lemma lambdaMin_diagonal_fin2 {a b : ℝ} (ha : a ≤ b) :
    lambdaMin (Matrix.diagonal ![a, b]) = a := by
  let M := Matrix.diagonal ![a, b]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp [e₀]
  have he₀_quad : ⟪M.toEuclideanLin e₀, e₀⟫ = a := by
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]; simp [e₀]
  have hlb : ∀ x ∈ {⟪M.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin 2)) (_ : ‖u‖ = 1)},
      a ≤ x := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg (u 1))
    have ha_eq : a = a * (u 0) ^ 2 + a * (u 1) ^ 2 := by rw [← mul_add, hsq, mul_one]
    linarith
  rw [lambdaMin_def]
  exact le_antisymm (csInf_le ⟨a, hlb⟩ ⟨e₀, he₀_norm, he₀_quad⟩)
    (le_csInf ⟨a, e₀, he₀_norm, he₀_quad⟩ hlb)

private lemma volume_closedBall_fin2 (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    rw [show (((2 : ℕ) : ℝ) / 2 + 1) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; norm_num
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm (r ^ 2) Real.pi]

private lemma volume_parabolic_region {a : ℝ} (ha : 0 ≤ a) :
    volume {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2} =
      ENNReal.ofReal (a ^ 3 / 3) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_pres : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let R : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ a ∧ 0 ≤ q.2 ∧ q.2 ≤ q.1 ^ 2}
  have hR_closed : IsClosed R :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (continuous_fst.pow 2))))
  have hpre : {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2} = e ⁻¹' R := rfl
  rw [hpre, he_pres.measure_preimage hR_closed.measurableSet.nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_apply hR_closed.measurableSet]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' R) =
      (Set.Icc (0 : ℝ) a).indicator (fun t ↦ ENNReal.ofReal (t ^ 2)) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) a
    · have hset : Prod.mk x ⁻¹' R = Set.Icc (0 : ℝ) (x ^ 2) := by
        ext y; simp only [Set.mem_preimage, R, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨_, _, hy0, hy2⟩ ↦ ⟨hy0, hy2⟩, fun ⟨hy0, hy2⟩ ↦ ⟨hx.1, hx.2, hy0, hy2⟩⟩
      rw [hset, Real.volume_Icc, sub_zero, Set.indicator_of_mem hx]
    · have hset : Prod.mk x ⁻¹' R = ∅ := by
        ext y; simp only [Set.mem_preimage, R, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]; exact fun h ↦ hx ⟨h.1, h.2.1⟩
      rw [hset, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [hsec, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 a) volume :=
    (continuous_pow 2).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 a)] (fun t : ℝ ↦ t ^ 2) :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    integral_pow, zero_pow (by norm_num : 3 ≠ 0), sub_zero, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]

end Helpers

/-! ### 1. E1: Step-Size Failure in Conical Contraction (`main.tex:1120-1123`) -/

section E1

/-- **Erratum E1 (`main.tex:1120-1123`)**: the paper's stated step size
`γ = (conicalCondNum M K * lambdaMax M)⁻¹` fails the conical contraction inequality at
`M = diag(0, 1)`, `v₀ = (√3 / 2, 1 / 2)`, `K = ℝ_+ v₀`, where `‖v₀ - γ M v₀‖² = 13/16 > 3/4`. -/
theorem counterexample_conical_singVal_paper_step :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, (1 : ℝ)]
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • v₀}
    let γ : ℝ := (conicalCondNum M K * lambdaMax M)⁻¹
    M.PosSemidef ∧
      v₀ ∈ K ∩ Metric.sphere 0 1 ∧
      lambdaMax M = 1 ∧
      conicalMinSingVal M K = 1 / 2 ∧
      conicalCondNum M K = 2 ∧
      ¬ (‖v₀ - γ • M.toEuclideanLin v₀‖ ≤
        Real.sqrt (1 - (conicalCondNum M K)⁻¹ ^ 2) * ‖v₀‖) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, (1 : ℝ)]
  set v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • v₀}
  have hM_psd : M.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hv₀_mem : v₀ ∈ K ∩ Metric.sphere 0 1 :=
    ⟨⟨1, zero_le_one, (one_smul ℝ v₀).symm⟩, by simpa [Metric.mem_sphere, dist_zero_right]⟩
  have hlam : lambdaMax M = 1 := lambdaMax_diagonal_fin2 (by norm_num)
  have hMv₀_norm : ‖M.toEuclideanLin v₀‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin2]
    simp only [M, toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, v₀]
    norm_num
  have hKsphere : K ∩ Metric.sphere 0 1 = {v₀} := by
    ext z; constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht, hv₀_norm,
        mul_one] at hz
      simp [hz]
    · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact hv₀_mem
  have hsing : conicalMinSingVal M K = 1 / 2 := by
    rw [conicalMinSingVal_def, hKsphere,
      show {‖M.toEuclideanLin z‖ | z ∈ ({v₀} : Set (EuclideanSpace ℝ (Fin 2)))} =
        {(1 / 2 : ℝ)} from by ext r; simp [hMv₀_norm], csInf_singleton]
  have hcond : conicalCondNum M K = 2 := by rw [conicalCondNum_def, hlam, hsing]; norm_num
  have hnot : ¬ (‖v₀ - (conicalCondNum M K * lambdaMax M)⁻¹ • M.toEuclideanLin v₀‖ ≤
      Real.sqrt (1 - (conicalCondNum M K)⁻¹ ^ 2) * ‖v₀‖) := by
    rw [hcond, hlam, hv₀_norm, mul_one, mul_one]; intro hle
    have hsq := sq_le_sq' (by
      linarith [norm_nonneg (v₀ - (2 : ℝ)⁻¹ • M.toEuclideanLin v₀),
        Real.sqrt_nonneg (1 - (2 : ℝ)⁻¹ ^ 2)]) hle
    rw [Real.sq_sqrt (by norm_num), norm_sq_fin2] at hsq
    have h0 : (v₀ - (2 : ℝ)⁻¹ • M.toEuclideanLin v₀) 0 = Real.sqrt 3 / 2 := by
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_diagonal_apply]; simp [v₀]
    have h1 : (v₀ - (2 : ℝ)⁻¹ • M.toEuclideanLin v₀) 1 = 1 / 4 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, M, toEuclideanLin_diagonal_apply,
        v₀, Matrix.cons_val_one]; norm_num
    rw [h0, h1] at hsq; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact ⟨hM_psd, hv₀_mem, hlam, hsing, hcond, hnot⟩

end E1

/-! ### 2. E2: Failure of `q ^ (k + 1)` Decay Exponent at `k = 0` -/

section E2

/-- **Erratum E2 (`main.tex:371, 476, 511, 568, 576`)**: a concrete two-point PnP-FBS instance on
`ℝ^2` satisfying every hypothesis of Theorem 3.2 Part 1 (`0 < q < 1`), where the paper's claimed
`q ^ (k + 1)` initial-error bound fails at `k = 0` for every step size `γ` and residual `C`. -/
theorem counterexample_q_pow_succ_at_zero :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S_Υ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ)]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    let M : ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
    let emp : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin 2)))
    let S_tilde := reducedCov P S_Υ
    let K := convexTangentCone (convexHull ℝ μ.support) x₁
    let q := (M ^ 2 / lambdaMin S_tilde) * Real.sqrt (1 - (conicalCondNum (B * A) K)⁻¹ ^ 2)
    IsProbabilityMeasure μ ∧
      SupportsInCompact X M μ ∧
      NoiseCovModel P S_Υ ∧
      SupportedInV P μ ∧
      RangeBInV P B ∧
      (B * A).PosSemidef ∧
      (∀ i, xs i ∈ μ.support) ∧
      x₁ ∈ convexHull ℝ μ.support ∧
      x₀ ∈ convexHull ℝ μ.support ∧
      (K ∩ Metric.sphere 0 1).Nonempty ∧
      (∀ z ∈ K, (B * A).toEuclideanLin z = 0 → z = 0) ∧
      M ^ 2 / lambdaMin S_tilde ≤ 1 ∧
      conicalCondNum (B * A) K = 2 ∧
      conicalCondNumRE (B * A) K = 2 ∧
      0 < q ∧ q < 1 ∧
      ∀ γ C : ℝ, ¬ (‖pnpIterate (mmseDenoiser P S_tilde emp) A B γ
          (A.toEuclideanLin x₁ + 0) x₀ 0 - x₁‖ ≤
        q ^ (0 + 1) * ‖x₀ - x₁‖ + ((1 - q ^ 0) / (1 - q)) * C) := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set S_Υ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  set B : Matrix (Fin 2) (Fin 2) ℝ := 1
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(1 / 2 : ℝ)]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  set X : Set (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  set xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  have hprob : IsProbabilityMeasure μ := two_point_prob_isProbabilityMeasure x₀ x₁
  have hXbound : ∀ x ∈ X, ‖x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]
    rcases hx with rfl | rfl <;> simp [x₀, x₁] <;> norm_num
  have hSuppX : SupportsInCompact X 1 μ :=
    (supportsInCompact_iff X 1 μ).mpr ⟨X.toFinite.isCompact, zero_lt_one, hXbound, by simp [μ, X]⟩
  have hP_orth : IsOrthonormalCols P := by simp [P]
  have hS_tilde_eq : reducedCov P S_Υ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [reducedCov_def, P, S_Υ]
  have hsubV : subspaceV P = ⊤ := by
    rw [subspaceV_def, eq_top_iff]; exact fun z _ ↦ ⟨z, toEuclideanLin_one_apply z⟩
  have hNoise : NoiseCovModel P S_Υ :=
    (noiseCovModel_iff P S_Υ).mpr ⟨by norm_num, hP_orth, Matrix.PosDef.one.posSemidef,
      by rw [hsubV, eq_top_iff]; exact fun z _ ↦ ⟨z, toEuclideanLin_one_apply z⟩,
      by rw [hS_tilde_eq]; exact Matrix.PosDef.one⟩
  have hV : SupportedInV P μ := by rw [supportedInV_iff, hsubV]; exact Set.subset_univ _
  have hRangeB : RangeBInV P B := by rw [rangeBInV_iff, hsubV]; exact le_top
  have hBA_eq : B * A = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by simp [B, A]
  have hBA_psd : (B * A).PosSemidef := by
    rw [hBA_eq]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsupp_eq : μ.support = {x₀, x₁} := two_point_prob_support x₀ x₁
  have hxs_supp : ∀ i, xs i ∈ μ.support := fun i ↦ by fin_cases i <;> simp [xs, hsupp_eq]
  have hx₁_conv : x₁ ∈ convexHull ℝ μ.support :=
    subset_convexHull ℝ μ.support (by simp [hsupp_eq])
  have hx₀_conv : x₀ ∈ convexHull ℝ μ.support :=
    subset_convexHull ℝ μ.support (by simp [hsupp_eq])
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 = 0 ∧ z 1 ≤ 0}
  have hK₀_closed : IsClosed K₀ :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hconv_set : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∧ z 1 ≤ 1 / 2} :=
    fun x hx y hy a b ha hb hab ↦ ⟨by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.1, hy.1, mul_zero, add_zero],
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2, hy.2]⟩
  have hconv_sub :
      convexHull ℝ μ.support ⊆ {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∧ z 1 ≤ 1 / 2} :=
    convexHull_min (fun y hy ↦ by rw [hsupp_eq] at hy; rcases hy with rfl | rfl <;> simp [x₀, x₁])
      hconv_set
  have hK_eq : convexTangentCone (convexHull ℝ μ.support) x₁ = K₀ := by
    rw [convexTangentCone_def]
    refine Set.Subset.antisymm (closure_minimal ?_ hK₀_closed) ?_
    · rintro _ ⟨t, ht, y, hy, rfl⟩
      have hy' := hconv_sub hy
      refine ⟨by simp [x₁, hy'.1], ?_⟩
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, x₁, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      nlinarith [ht, hy'.2]
    · intro z ⟨hz0, hz1⟩
      refine subset_closure ⟨-z 1, neg_nonneg.mpr hz1, x₀, hx₀_conv, ?_⟩
      ext i; fin_cases i
      · simp [x₀, x₁, hz0]
      · simp [x₀, x₁]; ring
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (-1 : ℝ)]
  have hKsphere : convexTangentCone (convexHull ℝ μ.support) x₁ ∩ Metric.sphere 0 1 = {u₀} := by
    rw [hK_eq]; ext z; constructor
    · rintro ⟨⟨hz0, hz1⟩, hzs⟩
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        norm_sq_fin2, hz0, zero_pow two_ne_zero, zero_add] at hzs
      have hz1_eq : z 1 = -1 := by nlinarith
      ext i; fin_cases i <;> simp [u₀, hz0, hz1_eq]
    · intro hz; rw [Set.mem_singleton_iff.mp hz]
      refine ⟨⟨by simp [u₀], by simp [u₀]⟩, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        norm_sq_fin2]; simp [u₀]
  have hK_ne : (convexTangentCone (convexHull ℝ μ.support) x₁ ∩ Metric.sphere 0 1).Nonempty := by
    rw [hKsphere]; exact ⟨u₀, rfl⟩
  have h_inj : ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x₁,
      (B * A).toEuclideanLin z = 0 → z = 0 := by
    rw [hK_eq, hBA_eq]; intro z _ hz
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hz
    simp only [toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, one_mul] at h0 h1
    ext i; fin_cases i
    · exact h0
    · change z 1 = 0; linarith
  have hS_tilde_min : lambdaMin (reducedCov P S_Υ) = 1 := by
    rw [hS_tilde_eq, show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact lambdaMin_diagonal_fin2 le_rfl
  have hcond_M : (1 : ℝ) ^ 2 / lambdaMin (reducedCov P S_Υ) ≤ 1 := by rw [hS_tilde_min]; norm_num
  have hBA_max : lambdaMax (B * A) = 1 := by
    rw [hBA_eq]; exact lambdaMax_diagonal_fin2_left (by norm_num)
  have hBA_u₀_norm : ‖(B * A).toEuclideanLin u₀‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin2, hBA_eq]
    simp only [toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u₀]
    norm_num
  have hBA_u₀_ray : ⟪(B * A).toEuclideanLin u₀, u₀⟫ = 1 / 2 := by
    rw [hBA_eq, inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]; simp [u₀]
  have hsing :
      conicalMinSingVal (B * A) (convexTangentCone (convexHull ℝ μ.support) x₁) = 1 / 2 := by
    rw [conicalMinSingVal_def, hKsphere]
    have hset : {‖(B * A).toEuclideanLin z‖ | z ∈ ({u₀} : Set (EuclideanSpace ℝ (Fin 2)))} =
        {(1 / 2 : ℝ)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hr⟩ ↦ by rw [← hr, hz, hBA_u₀_norm],
        fun hr ↦ ⟨u₀, rfl, by rw [hr, hBA_u₀_norm]⟩⟩
    rw [hset, csInf_singleton]
  have hray : conicalMinRayleigh (B * A) (convexTangentCone (convexHull ℝ μ.support) x₁) =
      1 / 2 := by
    rw [conicalMinRayleigh_def, hKsphere]
    have hset : {⟪(B * A).toEuclideanLin z, z⟫ |
        z ∈ ({u₀} : Set (EuclideanSpace ℝ (Fin 2)))} = {(1 / 2 : ℝ)} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hr⟩ ↦ by rw [← hr, hz, hBA_u₀_ray],
        fun hr ↦ ⟨u₀, rfl, by rw [hr, hBA_u₀_ray]⟩⟩
    rw [hset, csInf_singleton]
  have hκ : conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x₁) = 2 := by
    rw [conicalCondNum_def, hBA_max, hsing]; norm_num
  have hκRE : conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x₁) = 2 := by
    rw [conicalCondNumRE_def, hBA_max, hray]; norm_num
  set q := ((1 : ℝ) ^ 2 / lambdaMin (reducedCov P S_Υ)) *
    Real.sqrt (1 - (conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x₁))⁻¹ ^ 2)
  have hq_eq : q = Real.sqrt (3 / 4) := by simp only [q, hS_tilde_min, hκ]; norm_num
  have hq_pos : 0 < q := by rw [hq_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  have hq_lt : q < 1 := by rw [hq_eq, Real.sqrt_lt' zero_lt_one]; norm_num
  have hdist_x : ‖x₀ - x₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp [x₀, x₁]; norm_num
  have hfail : ∀ γ C : ℝ, ¬ (‖pnpIterate (mmseDenoiser P (reducedCov P S_Υ)
      (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (EuclideanSpace ℝ (Fin 2))))
      A B γ (A.toEuclideanLin x₁ + 0) x₀ 0 - x₁‖ ≤
      q ^ (0 + 1) * ‖x₀ - x₁‖ + ((1 - q ^ 0) / (1 - q)) * C) := fun γ C hle ↦ by
    rw [pnpIterate_zero, pow_zero, sub_self, zero_div, zero_mul, add_zero, zero_add, pow_one,
      hdist_x, mul_one] at hle
    linarith
  exact ⟨hprob, hSuppX, hNoise, hV, hRangeB, hBA_psd, hxs_supp, hx₁_conv, hx₀_conv, hK_ne,
    h_inj, hcond_M, hκ, hκRE, hq_pos, hq_lt, hfail⟩

end E2

/-! ### 5. E5: Necessity of Strict Inequality in Theorem 3.11 (`main.tex:566, 572`) -/

section E5

/-- **Erratum E5 (`main.tex:566, 572`)**: the non-strict condition-number bound
`κ ≤ (1 - L_DN ^ (-2)) ^ (-1/2)` allows `L_DN = 2 / √3`, `B * A = diag(1, 1/2)`, `κ = 2`,
for which `q = L_DN * √(1 - κ⁻²) = 1`. -/
theorem counterexample_nn_non_strict_cond_eq_one :
    let L_DN : ℝ := 2 / Real.sqrt 3
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt (1 / 2)]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt (1 / 2)]
    let κ : ℝ := conicalCondNum (B * A) Set.univ
    1 < L_DN ∧
      (B * A).PosSemidef ∧
      κ = 2 ∧
      conicalCondNumRE (B * A) Set.univ = 2 ∧
      κ ≤ (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) ∧
      L_DN * Real.sqrt (1 - κ⁻¹ ^ 2) = 1 ∧
      ¬ (L_DN * Real.sqrt (1 - κ⁻¹ ^ 2) < 1) := by
  dsimp only
  set L_DN : ℝ := 2 / Real.sqrt 3
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt (1 / 2)]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt (1 / 2)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hLDN_gt : 1 < L_DN := by rw [one_lt_div hsqrt3_pos, Real.sqrt_lt' (by norm_num)]; norm_num
  have hBA_eq : B * A = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · simp
    · exact Real.mul_self_sqrt (by norm_num)
  have hBA_psd : (B * A).PosSemidef := by
    rw [hBA_eq]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hBA_max : lambdaMax (B * A) = 1 := by
    rw [hBA_eq]; exact lambdaMax_diagonal_fin2_left (by norm_num)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_mem : e₁ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere 0 1 := by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_sq_fin2]; simp [e₁]
  have hsing_val : conicalMinSingVal (B * A) Set.univ = 1 / 2 := by
    have he₁_norm : ‖(B * A).toEuclideanLin e₁‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_fin2, hBA_eq]
      simp only [toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e₁]
      norm_num
    have hlb : ∀ x ∈ {‖(B * A).toEuclideanLin z‖ |
        z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere 0 1}, 1 / 2 ≤ x := by
      rintro _ ⟨z, ⟨_, hzs⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hzs
      have hz_sq : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hzs, one_pow]
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), norm_sq_fin2, hBA_eq]
      simp only [toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    rw [conicalMinSingVal_def]
    exact le_antisymm (csInf_le ⟨1 / 2, hlb⟩ ⟨e₁, he₁_mem, he₁_norm⟩)
      (le_csInf ⟨1 / 2, e₁, he₁_mem, he₁_norm⟩ hlb)
  have hray_val : conicalMinRayleigh (B * A) Set.univ = 1 / 2 := by
    have he₁_ray : ⟪(B * A).toEuclideanLin e₁, e₁⟫ = 1 / 2 := by
      rw [hBA_eq, inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]; simp [e₁]
    have hlb : ∀ x ∈ {⟪(B * A).toEuclideanLin z, z⟫ |
        z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere 0 1}, 1 / 2 ≤ x := by
      rintro _ ⟨z, ⟨_, hzs⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hzs
      have hz_sq : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by rw [← norm_sq_fin2, hzs, one_pow]
      rw [hBA_eq, inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    rw [conicalMinRayleigh_def]
    exact le_antisymm (csInf_le ⟨1 / 2, hlb⟩ ⟨e₁, he₁_mem, he₁_ray⟩)
      (le_csInf ⟨1 / 2, e₁, he₁_mem, he₁_ray⟩ hlb)
  have hκ : conicalCondNum (B * A) Set.univ = 2 := by
    rw [conicalCondNum_def, hBA_max, hsing_val]; norm_num
  have hκRE : conicalCondNumRE (B * A) Set.univ = 2 := by
    rw [conicalCondNumRE_def, hBA_max, hray_val]; norm_num
  have hrpow_eq : (1 - L_DN ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) = 2 := by
    have hsq : L_DN ^ (2 : ℝ) = 4 / 3 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [Real.rpow_neg (le_of_lt (lt_trans zero_lt_one hLDN_gt)), hsq]; norm_num
  have hq_eq : L_DN * Real.sqrt (1 - (conicalCondNum (B * A) Set.univ)⁻¹ ^ 2) = 1 := by
    rw [hκ, show (1 : ℝ) - (2 : ℝ)⁻¹ ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [L_DN]; field_simp [ne_of_gt hsqrt3_pos]
  exact ⟨hLDN_gt, hBA_psd, hκ, hκRE, by rw [hκ, hrpow_eq], hq_eq, by rw [hq_eq]; norm_num⟩

end E5

/-! ### 3. E3: Necessity of Ahlfors Local Volume Regularity in Lemma 5.3 (`main.tex:1134-1140`) -/

section E3

/-- **Erratum E3 (`main.tex:574, 1134-1140`)**: the parabolic cusp
`S = {(x, y) ∈ ℝ² | 0 ≤ x ≤ 1, 0 ≤ y ≤ x²}` with density `3 • volume.restrict S` satisfies all
standing hypotheses and the uniform density lower bound `3 * volume U ≤ (Pᵀ_* μ) U`, yet Lemma
5.3's ball-measure lower bound fails at `0` for every constant `c_prob > 0`. -/
theorem counterexample_ahlfors_parabolic_cusp :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S_Υ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2}
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (3 : ℝ≥0∞) • volume.restrict S
    IsProbabilityMeasure μ ∧
      SupportsInCompact S (Real.sqrt 2) μ ∧
      NoiseCovModel P S_Υ ∧
      SupportedInV P μ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ μ.support ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet U →
        U ⊆ Pᵀ.toEuclideanLin '' μ.support →
        ENNReal.ofReal 3 * volume U ≤ μ.map Pᵀ.toEuclideanLin U) ∧
      (∀ c_prob > 0, ∃ δ > 0,
        μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) <
          ENNReal.ofReal c_prob * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)) := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℝ := 1
  set S_Υ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2}
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) := (3 : ℝ≥0∞) • volume.restrict S
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 1) ((PiLp.continuous_apply 2 _ 0).pow 2))))
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num), norm_sq_fin2]
    rcases hp with ⟨hp00, hp01, hp10, hp12⟩
    have hp0sq : (p 0) ^ 2 ≤ 1 := by nlinarith
    have hp1sq : (p 1) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)).of_isClosed_subset
      hS_closed hS_sub
  have hvolS : volume S = ENNReal.ofReal (1 / 3) := by
    simpa [S] using volume_parabolic_region zero_le_one
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [show μ Set.univ = (3 : ℝ≥0∞) * volume (Set.univ ∩ S) by
      simp [μ, Measure.restrict_apply MeasurableSet.univ], Set.univ_inter, hvolS,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hSuppX : SupportsInCompact S (Real.sqrt 2) μ :=
    (supportsInCompact_iff S (Real.sqrt 2) μ).mpr ⟨hS_comp, Real.sqrt_pos.mpr (by norm_num),
      fun p hp ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub hp,
      by simp [μ, Measure.restrict_apply hS_closed.measurableSet.compl]⟩
  have hP_orth : IsOrthonormalCols P := by simp [P]
  have hsubV : subspaceV P = ⊤ := by
    rw [subspaceV_def, eq_top_iff]; exact fun z _ ↦ ⟨z, toEuclideanLin_one_apply z⟩
  have hNoise : NoiseCovModel P S_Υ :=
    (noiseCovModel_iff P S_Υ).mpr ⟨by norm_num, hP_orth, Matrix.PosDef.one.posSemidef,
      by rw [hsubV, eq_top_iff]; exact fun z _ ↦ ⟨z, toEuclideanLin_one_apply z⟩,
      by simp [reducedCov_def, P, S_Υ, Matrix.PosDef.one]⟩
  have hV : SupportedInV P μ := by rw [supportedInV_iff, hsubV]; exact Set.subset_univ _
  have hsupp_eq : μ.support = S := by
    refine Set.Subset.antisymm hSuppX.support_subset fun p hp ↦ ?_
    by_contra hnot
    obtain ⟨U, hU_nhds, hμU⟩ := Measure.notMem_support_iff_exists.mp hnot
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let S_int : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | 0 < q 0 ∧ q 0 < 1 ∧ 0 < q 1 ∧ q 1 < (q 0) ^ 2}
    have hSint_open : IsOpen S_int :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
            (isOpen_lt (PiLp.continuous_apply 2 _ 1) ((PiLp.continuous_apply 2 _ 0).pow 2))))
    have hSint_sub : S_int ⊆ S := fun q ⟨hq0, hq1, hq2, hq3⟩ ↦
      ⟨le_of_lt hq0, le_of_lt hq1, le_of_lt hq2, le_of_lt hq3⟩
    rcases hp with ⟨hp00, hp01, hp10, hp12⟩
    let η : ℝ := min (1 / 4) (ε / 16)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
    have hη_le_eps : η ≤ ε / 16 := min_le_right _ _
    let x' : ℝ := if p 0 ≤ 1 / 2 then p 0 + η else p 0 - η
    have hx'_mem : 0 < x' ∧ x' < 1 ∧ |x' - p 0| = η := by
      by_cases hle : p 0 ≤ 1 / 2
      · simp only [x', hle, ↓reduceIte]
        exact ⟨by linarith, by linarith, by rw [add_sub_cancel_left, abs_of_pos hη_pos]⟩
      · simp only [x', hle, ↓reduceIte]; push Not at hle
        exact ⟨by linarith, by linarith, by rw [show p 0 - η - p 0 = -η by ring, abs_neg,
          abs_of_pos hη_pos]⟩
    have hx'_sq : p 1 - ε / 4 < x' ^ 2 := by
      by_cases hle : p 0 ≤ 1 / 2
      · simp only [x', hle, ↓reduceIte]; nlinarith [sq_nonneg η]
      · simp only [x', hle, ↓reduceIte]; push Not at hle; nlinarith [sq_nonneg η]
    let a : ℝ := max 0 (p 1 - ε / 4)
    let b : ℝ := min (x' ^ 2) (p 1 + ε / 4)
    have hab : a < b := by
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨sq_pos_of_pos hx'_mem.1, hx'_sq⟩, ⟨by linarith, by linarith⟩⟩
    let y' : ℝ := (a + b) / 2
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x', y']
    have hq_Sint : q ∈ S_int := by
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb_sq : b ≤ x' ^ 2 := min_le_left _ _
      refine ⟨by simpa [q] using hx'_mem.1, by simpa [q] using hx'_mem.2.1, ?_, ?_⟩
      · change 0 < (a + b) / 2; linarith
      · change (a + b) / 2 < x' ^ 2; linarith
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (le_of_lt hε), norm_sq_fin2]
      have ha1 : p 1 - ε / 4 ≤ a := le_max_right _ _
      have hb1 : b ≤ p 1 + ε / 4 := min_le_right _ _
      have hy_diff : |y' - p 1| ≤ ε / 4 := by dsimp only [y']; rw [abs_le]; constructor <;> linarith
      have hx_sq : (q 0 - p 0) ^ 2 ≤ (ε / 16) ^ 2 := by
        change (x' - p 0) ^ 2 ≤ (ε / 16) ^ 2
        rw [← sq_abs (x' - p 0), hx'_mem.2.2]; exact pow_le_pow_left₀ hη_pos.le hη_le_eps 2
      have hy_sq : (q 1 - p 1) ^ 2 ≤ (ε / 4) ^ 2 := by
        change (y' - p 1) ^ 2 ≤ (ε / 4) ^ 2
        rw [← sq_abs (y' - p 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hy_diff 2
      change (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 < ε ^ 2; nlinarith [sq_pos_of_pos hε]
    have hvol_pos : 0 < volume (Metric.ball p ε ∩ S_int) :=
      (Metric.isOpen_ball.inter hSint_open).measure_pos volume ⟨q, hq_ball, hq_Sint⟩
    have hμ_pos : 0 < μ U := calc
      (0 : ℝ≥0∞) < (3 : ℝ≥0∞) * volume (Metric.ball p ε ∩ S_int) :=
        ENNReal.mul_pos (by norm_num) (ne_of_gt hvol_pos)
      _ ≤ (3 : ℝ≥0∞) * volume (Metric.ball p ε ∩ S) := by gcongr
      _ = μ (Metric.ball p ε) := by
          simp [μ, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      _ ≤ μ U := measure_mono hball
    rw [hμU] at hμ_pos; exact lt_irrefl 0 hμ_pos
  have h0_supp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ μ.support := by rw [hsupp_eq]; simp [S]
  have hPt_eq :
      (Pᵀ.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id :=
    funext fun z ↦ by simp [P]
  have hdens : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal 3 * volume U ≤ μ.map Pᵀ.toEuclideanLin U := fun U hU_meas hU_sub ↦ by
    have hUS : U ⊆ S := by simpa [hPt_eq, hsupp_eq] using hU_sub
    rw [hPt_eq, Measure.map_id]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply hU_meas,
      Set.inter_eq_left.mpr hUS]
    norm_num
  have hfail : ∀ c_prob > 0, ∃ δ > 0,
      μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) <
        ENNReal.ofReal c_prob * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) := by
    intro c_prob hc_pos
    refine ⟨c_prob / 2, half_pos hc_pos, ?_⟩
    set δ : ℝ := c_prob / 2
    have hδ_pos : 0 < δ := half_pos hc_pos
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ ∩ S ⊆
        {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ δ ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2} := by
      intro p ⟨hp_ball, hpS⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
      exact ⟨hpS.1, le_trans (le_abs_self _) (le_trans (PiLp.norm_apply_le p 0) hp_ball),
        hpS.2.2.1, hpS.2.2.2⟩
    have hμ_le : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) ≤
        ENNReal.ofReal (δ ^ 3) := calc
      μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)
          = (3 : ℝ≥0∞) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ ∩ S) := by
            simp [μ, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
      _ ≤ (3 : ℝ≥0∞) * volume {p : EuclideanSpace ℝ (Fin 2) |
            0 ≤ p 0 ∧ p 0 ≤ δ ∧ 0 ≤ p 1 ∧ p 1 ≤ (p 0) ^ 2} := by gcongr
      _ = ENNReal.ofReal 3 * ENNReal.ofReal (δ ^ 3 / 3) := by
            rw [volume_parabolic_region (le_of_lt hδ_pos)]; norm_num
      _ = ENNReal.ofReal (δ ^ 3) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hvol_eq : ENNReal.ofReal c_prob *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) =
        ENNReal.ofReal (c_prob * (Real.pi * δ ^ 2)) := by
      rw [volume_closedBall_fin2 0 (le_of_lt hδ_pos), ← ENNReal.ofReal_mul (le_of_lt hc_pos)]
    have hlt_real : δ ^ 3 < c_prob * (Real.pi * δ ^ 2) := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have hlt1 : δ < c_prob * Real.pi := by dsimp [δ]; nlinarith
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ < (c_prob * Real.pi) * δ ^ 2 := mul_lt_mul_of_pos_right hlt1 hδ_sq
        _ = c_prob * (Real.pi * δ ^ 2) := by ring
    have hlt : ENNReal.ofReal (δ ^ 3) < ENNReal.ofReal (c_prob * (Real.pi * δ ^ 2)) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_pos (mul_pos Real.pi_pos
        (sq_pos_of_pos hδ_pos)))).mpr hlt_real
    exact lt_of_le_of_lt hμ_le (by rwa [hvol_eq])
  exact ⟨hprob, hSuppX, hNoise, hV, h0_supp, hdens, hfail⟩

end E3

/-! ### 4. E4: Failure of Euclidean Monotonicity in Appendix B (`main.tex:1590-1605`) -/

section E4

private lemma tendsto_matrix {m n : Type*} {f : ℕ → Matrix m n ℝ} {L : Matrix m n ℝ}
    (h : ∀ i j, Tendsto (fun k ↦ f k i j) atTop (𝓝 (L i j))) :
    Tendsto f atTop (𝓝 L) := by
  have hof : Continuous (Matrix.of : (m → n → ℝ) → Matrix m n ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hpi : Tendsto (fun k ↦ fun i j ↦ f k i j) atTop (𝓝 (fun i j ↦ L i j)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  exact (hof.tendsto _).comp hpi

private lemma weightedNorm_diagonal_fin2_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    weightedNorm (Matrix.diagonal ![a, b]) v ^ 2 = a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
  have hpsd : (Matrix.diagonal ![a, b]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> assumption
  rw [sq_weightedNorm hpsd, weightedInner_apply, real_inner_comm,
    inner_diagonal_toEuclideanLin_self, Fin.sum_univ_two]
  simp

private lemma weightedLimitDenoiser_two_point_of_lt {Λ : Matrix (Fin 2) (Fin 2) ℝ}
    {x y z : EuclideanSpace ℝ (Fin 2)}
    (hlt : weightedNorm Λ (x - z) ^ 2 < weightedNorm Λ (y - z) ^ 2) :
    weightedLimitDenoiser Λ {x, y} z = {x} := by
  have hlt_n : weightedNorm Λ (x - z) < weightedNorm Λ (y - z) := by
    nlinarith [weightedNorm_nonneg Λ (x - z), weightedNorm_nonneg Λ (y - z)]
  have hdist : weightedDist Λ {x, y} z = weightedNorm Λ (x - z) := by
    rw [weightedDist_def]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨x, Or.inl rfl, rfl⟩)
      (le_csInf ⟨_, x, Or.inl rfl, rfl⟩ ?_)
    · rintro _ ⟨w, _, rfl⟩; exact weightedNorm_nonneg Λ _
    · rintro _ ⟨w, rfl | rfl, rfl⟩
      · exact le_rfl
      · exact le_of_lt hlt_n
  have hproj : weightedProj Λ {x, y} z = {x} := by
    ext w
    rw [mem_weightedProj_iff, hdist, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hw⟩
      · rfl
      · exfalso; exact ne_of_gt hlt_n hw
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  rw [weightedLimitDenoiser_def, hproj, convexHull_singleton]

private lemma two_point_e4_setup :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    IsProbabilityMeasure μ ∧
      SupportsInCompact {x₀, x₁} (Real.sqrt 2) μ ∧
      SupportedInV (1 : Matrix (Fin 2) (Fin 2) ℝ) μ ∧
      μ.support = {x₀, x₁} := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hprob : IsProbabilityMeasure μ := two_point_prob_isProbabilityMeasure x₀ x₁
  have hbound : ∀ x ∈ ({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 2))), ‖x‖ ≤ Real.sqrt 2 := by
    intro x hx
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num), norm_sq_fin2]
    rcases hx with rfl | rfl <;> simp [x₀, x₁]; norm_num
  have hSuppX : SupportsInCompact {x₀, x₁} (Real.sqrt 2) μ := by
    refine (supportsInCompact_iff _ _ _).mpr ⟨({x₀, x₁} : Set _).toFinite.isCompact,
      Real.sqrt_pos.mpr (by norm_num), hbound, ?_⟩
    simp [μ]
  have hsubV : subspaceV (1 : Matrix (Fin 2) (Fin 2) ℝ) = ⊤ := by
    rw [subspaceV_def, eq_top_iff]
    intro z _; exact ⟨z, toEuclideanLin_one_apply z⟩
  have hV : SupportedInV (1 : Matrix (Fin 2) (Fin 2) ℝ) μ := by
    rw [supportedInV_iff, hsubV]; exact Set.subset_univ _
  exact ⟨hprob, hSuppX, hV, two_point_prob_support x₀ x₁⟩

/-- **Erratum E4, part 1 (`main.tex:1590-1605`)**: for positive-definite anisotropic
`Λ = diag(1, 1/100)` and `μ = ½ δ_{(0,0)} + ½ δ_{(1,1)}`, the weighted limit denoiser
`weightedLimitDenoiser Λ μ.support` maps `z₁ = (1/4, 0)` to `{(0,0)}` and `z₂ = (3/4, -10)`
to `{(1,1)}`, giving `⟪(1,1) - (0,0), z₂ - z₁⟫ = -19/2 < 0` (not Euclidean monotone). -/
theorem counterexample_anisotropic_lambda_not_euclidean_monotone :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 100 : ℝ)]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, (0 : ℝ)]
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, (-10 : ℝ)]
    Λ.PosDef ∧
      IsProbabilityMeasure μ ∧
      SupportsInCompact {x₀, x₁} (Real.sqrt 2) μ ∧
      SupportedInV (1 : Matrix (Fin 2) (Fin 2) ℝ) μ ∧
      weightedLimitDenoiser Λ μ.support z₁ = {x₀} ∧
      weightedLimitDenoiser Λ μ.support z₂ = {x₁} ∧
      ⟪x₁ - x₀, z₂ - z₁⟫ = -(19 / 2 : ℝ) ∧
      ⟪x₁ - x₀, z₂ - z₁⟫ < 0 ∧
      ¬ MonotoneOperator.IsSetMonotone (weightedLimitDenoiser Λ μ.support) := by
  dsimp only
  set Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 100 : ℝ)]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  set z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, (0 : ℝ)]
  set z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, (-10 : ℝ)]
  obtain ⟨hprob, hSuppX, hV, hsupp_eq⟩ := two_point_e4_setup
  have hΛ_pd : Λ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hz₁_lt : weightedNorm Λ (x₀ - z₁) ^ 2 < weightedNorm Λ (x₁ - z₁) ^ 2 := by
    rw [weightedNorm_diagonal_fin2_sq zero_le_one (by norm_num),
      weightedNorm_diagonal_fin2_sq zero_le_one (by norm_num)]
    simp [x₀, x₁, z₁]; norm_num
  have hz₂_lt : weightedNorm Λ (x₁ - z₂) ^ 2 < weightedNorm Λ (x₀ - z₂) ^ 2 := by
    rw [weightedNorm_diagonal_fin2_sq zero_le_one (by norm_num),
      weightedNorm_diagonal_fin2_sq zero_le_one (by norm_num)]
    simp [x₀, x₁, z₂]; norm_num
  have hD₁ : weightedLimitDenoiser Λ μ.support z₁ = {x₀} := by
    rw [hsupp_eq]; exact weightedLimitDenoiser_two_point_of_lt hz₁_lt
  have hD₂ : weightedLimitDenoiser Λ μ.support z₂ = {x₁} := by
    rw [hsupp_eq, Set.pair_comm]; exact weightedLimitDenoiser_two_point_of_lt hz₂_lt
  have hinner_eq : ⟪x₁ - x₀, z₂ - z₁⟫ = -(19 / 2 : ℝ) := by
    rw [inner_fin2]; simp [x₀, x₁, z₁, z₂]; norm_num
  have hnot_mono : ¬ MonotoneOperator.IsSetMonotone (weightedLimitDenoiser Λ μ.support) := by
    intro hmono
    rw [MonotoneOperator.isSetMonotone_iff] at hmono
    have hle := hmono (show x₁ ∈ weightedLimitDenoiser Λ μ.support z₂ by rw [hD₂]; rfl)
      (show x₀ ∈ weightedLimitDenoiser Λ μ.support z₁ by rw [hD₁]; rfl)
    rw [real_inner_comm] at hle
    linarith
  exact ⟨hΛ_pd, hprob, hSuppX, hV, hD₁, hD₂, hinner_eq, by linarith, hnot_mono⟩

/-- **Erratum E4, part 2 (`main.tex:1590-1605`)**: for `S_k = diag((k+1)⁻², (k+1)⁻¹) → 0`
with normalized precision limit `‖S_k⁻¹‖⁻¹ • S_k⁻¹ = λ_min(S_k) • U_k → Λ₀ = diag(1, 0)`,
the limit denoiser `weightedLimitDenoiser Λ₀ μ.support` satisfies `x₀ ∈ D^{0, Λ₀}(z₁)` and
`x₁ ∈ D^{0, Λ₀}(z₂)` with `⟪x₁ - x₀, z₂ - z₁⟫ = -19/2 < 0`, refuting Euclidean (maximal)
monotonicity claimed in Appendix B (`main.tex:1601`). -/
theorem counterexample_singular_lambda_nonmonotone :
    let Λ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
    let S_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ Matrix.diagonal ![((k : ℝ) + 1)⁻¹ ^ 2, ((k : ℝ) + 1)⁻¹]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, (0 : ℝ)]
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, (-10 : ℝ)]
    Λ₀.PosSemidef ∧
      (∀ k, (S_k k).PosDef) ∧
      Tendsto S_k atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖⁻¹ • (S_k k)⁻¹)
        atTop (𝓝 Λ₀) ∧
      Tendsto (fun k ↦ (lambdaMin (S_k k)) • precisionOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (S_k k))
        atTop (𝓝 Λ₀) ∧
      IsProbabilityMeasure μ ∧
      SupportsInCompact {x₀, x₁} (Real.sqrt 2) μ ∧
      SupportedInV (1 : Matrix (Fin 2) (Fin 2) ℝ) μ ∧
      x₀ ∈ weightedLimitDenoiser Λ₀ μ.support z₁ ∧
      x₁ ∈ weightedLimitDenoiser Λ₀ μ.support z₂ ∧
      ⟪x₁ - x₀, z₂ - z₁⟫ = -(19 / 2 : ℝ) ∧
      ⟪x₁ - x₀, z₂ - z₁⟫ < 0 ∧
      ¬ MonotoneOperator.IsSetMonotone (weightedLimitDenoiser Λ₀ μ.support) ∧
      ¬ MonotoneOperator.IsMaximalMonotone (weightedLimitDenoiser Λ₀ μ.support) := by
  dsimp only
  set Λ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (0 : ℝ)]
  let S_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ Matrix.diagonal ![((k : ℝ) + 1)⁻¹ ^ 2, ((k : ℝ) + 1)⁻¹]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (0 : ℝ)]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 : ℝ)]
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  set z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, (0 : ℝ)]
  set z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, (-10 : ℝ)]
  obtain ⟨hprob, hSuppX, hV, hsupp_eq⟩ := two_point_e4_setup
  have hΛ₀_psd : Λ₀.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_pd : ∀ k, (S_k k).PosDef := fun k ↦
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity
  have hinv_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hS_lim : Tendsto S_k atTop (𝓝 0) := by
    refine tendsto_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [S_k] using hinv_seq.pow 2
    · simp [S_k]
    · simp [S_k]
    · simpa [S_k] using hinv_seq
  have hSk_inv : ∀ k, (S_k k)⁻¹ = Matrix.diagonal ![((k : ℝ) + 1) ^ 2, (k : ℝ) + 1] := by
    intro k
    refine Matrix.inv_eq_right_inv ?_
    have hc_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show S_k k = Matrix.diagonal ![((k : ℝ) + 1)⁻¹ ^ 2, ((k : ℝ) + 1)⁻¹] from rfl,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc_ne]
  have hop_norm : ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖ = ((k : ℝ) + 1) ^ 2 := by
    intro k
    set c : ℝ := (k : ℝ) + 1
    have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖ ≤ c ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg c) fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg c) (norm_nonneg x)), mul_pow,
        norm_sq_fin2, norm_sq_fin2]
      have hx0 : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹ x) 0) = c ^ 2 * x 0 := by
        rw [Matrix.toEuclideanCLM_apply, hSk_inv, toEuclideanLin_diagonal_apply]; simp [c]
      have hx1 : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹ x) 1) = c * x 1 := by
        rw [Matrix.toEuclideanCLM_apply, hSk_inv, toEuclideanLin_diagonal_apply]; simp [c]
      rw [hx0, hx1]
      have hc_le : c ^ 2 ≤ (c ^ 2) ^ 2 := by
        have hcsq : 1 ≤ c ^ 2 := by nlinarith
        nlinarith
      calc (c ^ 2 * x 0) ^ 2 + (c * x 1) ^ 2
          = (c ^ 2) ^ 2 * (x 0) ^ 2 + c ^ 2 * (x 1) ^ 2 := by ring
        _ ≤ (c ^ 2) ^ 2 * (x 0) ^ 2 + (c ^ 2) ^ 2 * (x 1) ^ 2 := by gcongr
        _ = (c ^ 2) ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) := by ring
    have hge : c ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖ := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (0 : ℝ)]
      have he₀_norm : ‖e₀‖ ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp [e₀]
      have he₀_val : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹ e₀‖ = c ^ 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg c), norm_sq_fin2, Matrix.toEuclideanCLM_apply,
          hSk_inv, toEuclideanLin_diagonal_apply, toEuclideanLin_diagonal_apply]
        simp [c, e₀]
      rw [← he₀_val]
      exact ContinuousLinearMap.unit_le_opNorm _ e₀ he₀_norm
    exact le_antisymm hle hge
  have hnorm_lim_eq : ∀ k,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖⁻¹ • (S_k k)⁻¹ =
        Matrix.diagonal ![1, ((k : ℝ) + 1)⁻¹] := by
    intro k
    rw [hop_norm, hSk_inv]
    have hc_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc_ne]
  have hnorm_lim :
      Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖⁻¹ • (S_k k)⁻¹)
        atTop (𝓝 Λ₀) := by
    simp_rw [hnorm_lim_eq]
    refine tendsto_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [Λ₀]
    · simp [Λ₀]
    · simp [Λ₀]
    · simpa [Λ₀] using hinv_seq
  have hlam_eq : ∀ k, lambdaMin (S_k k) = ((k : ℝ) + 1)⁻¹ ^ 2 := fun k ↦ by
    apply lambdaMin_diagonal_fin2
    have hc1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    rw [sq]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) hinv_le
  have hprec_eq : ∀ k,
      (lambdaMin (S_k k)) • precisionOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (S_k k) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S_k k)⁻¹‖⁻¹ • (S_k k)⁻¹ := fun k ↦ by
    rw [hlam_eq, hop_norm, precisionOp_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      inv_pow]
  have hprec_lim :
      Tendsto (fun k ↦ (lambdaMin (S_k k)) • precisionOp (1 : Matrix (Fin 2) (Fin 2) ℝ) (S_k k))
        atTop (𝓝 Λ₀) := by
    simp_rw [hprec_eq]; exact hnorm_lim
  have hz₁_lt : weightedNorm Λ₀ (x₀ - z₁) ^ 2 < weightedNorm Λ₀ (x₁ - z₁) ^ 2 := by
    rw [weightedNorm_diagonal_fin2_sq zero_le_one le_rfl,
      weightedNorm_diagonal_fin2_sq zero_le_one le_rfl]
    simp [x₀, x₁, z₁]; norm_num
  have hz₂_lt : weightedNorm Λ₀ (x₁ - z₂) ^ 2 < weightedNorm Λ₀ (x₀ - z₂) ^ 2 := by
    rw [weightedNorm_diagonal_fin2_sq zero_le_one le_rfl,
      weightedNorm_diagonal_fin2_sq zero_le_one le_rfl]
    simp [x₀, x₁, z₂]; norm_num
  have hx₀_mem : x₀ ∈ weightedLimitDenoiser Λ₀ μ.support z₁ := by
    rw [hsupp_eq, weightedLimitDenoiser_two_point_of_lt hz₁_lt]; rfl
  have hx₁_mem : x₁ ∈ weightedLimitDenoiser Λ₀ μ.support z₂ := by
    rw [hsupp_eq, Set.pair_comm, weightedLimitDenoiser_two_point_of_lt hz₂_lt]; rfl
  have hinner_eq : ⟪x₁ - x₀, z₂ - z₁⟫ = -(19 / 2 : ℝ) := by
    rw [inner_fin2]; simp [x₀, x₁, z₁, z₂]; norm_num
  have hnot_mono : ¬ MonotoneOperator.IsSetMonotone (weightedLimitDenoiser Λ₀ μ.support) := by
    intro hmono
    rw [MonotoneOperator.isSetMonotone_iff] at hmono
    have hle := hmono hx₁_mem hx₀_mem
    rw [real_inner_comm] at hle
    linarith
  have hnot_max : ¬ MonotoneOperator.IsMaximalMonotone (weightedLimitDenoiser Λ₀ μ.support) :=
    fun hmax ↦ hnot_mono hmax.isSetMonotone
  exact ⟨hΛ₀_psd, hS_pd, hS_lim, hnorm_lim, hprec_lim, hprob, hSuppX, hV, hx₀_mem, hx₁_mem,
    hinner_eq, by linarith, hnot_mono, hnot_max⟩

end E4

/-! ### 6. Standing-Hypothesis Non-Vacuity (`joint_standing_assumptions_nonvacuous`) -/

section NonVacuity

private lemma nonvacuity_P_apply (P : Matrix (Fin 3) (Fin 2) ℝ)
    (hP : P = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]])
    (u : EuclideanSpace ℝ (Fin 2)) :
    (P.toEuclideanLin u) 0 = u 0 ∧ (P.toEuclideanLin u) 1 = u 1 ∧ (P.toEuclideanLin u) 2 = 0 := by
  subst hP
  refine ⟨?_, ?_, ?_⟩ <;>
  · change ((Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]).mulVec u.ofLp) _ = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma nonvacuity_lambdaMax_diag_fin3 :
    lambdaMax (Matrix.diagonal ![1, (1 / 2 : ℝ), 0]) = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ), 0]
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin3]; simp [e₀]
  have he₀_quad : ⟪M.toEuclideanLin e₀, e₀⟫ = 1 := by
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_three]; simp [e₀]
  have hub : ∀ x ∈ {⟪M.toEuclideanLin u, u⟫ | (u : EuclideanSpace ℝ (Fin 3)) (_ : ‖u‖ = 1)},
      x ≤ 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [inner_diagonal_toEuclideanLin_self, Fin.sum_univ_three]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by rw [← norm_sq_fin3, hu, one_pow]
    simp; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  rw [lambdaMax_def]
  exact le_antisymm (csSup_le ⟨1, e₀, he₀_norm, he₀_quad⟩ hub)
    (le_csSup ⟨1, hub⟩ ⟨e₀, he₀_norm, he₀_quad⟩)

private lemma nonvacuity_ahlfors_ball_subset
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let w : EuclideanSpace ℝ (Fin 2) :=
      if ‖z‖ ≤ δ / 2 then z else (1 - (δ / 2) / ‖z‖) • z
    Metric.closedBall w (δ / 2) ⊆
      Metric.closedBall z δ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro w y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  dsimp only [w] at hy
  split_ifs at hy with hle
  · refine ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, show y = (y - z) + z by abel]
    linarith [norm_add_le (y - z) z]
  · push Not at hle
    set c : ℝ := 1 - (δ / 2) / ‖z‖
    have hzn : 0 < ‖z‖ := lt_trans (half_pos hδ0) hle
    have hcp : 0 < c := by rw [sub_pos, div_lt_one hzn]; exact hle
    have hwz : ‖c • z - z‖ = δ / 2 := by
      rw [show c • z - z = (-((δ / 2) / ‖z‖)) • z by dsimp [c]; module, norm_smul, norm_neg,
        Real.norm_of_nonneg (div_nonneg (half_pos hδ0).le hzn.le), div_mul_cancel₀ _ hzn.ne']
    have hwn : ‖c • z‖ = ‖z‖ - δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hcp.le, sub_mul, one_mul, div_mul_cancel₀ _ hzn.ne']
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, show y - z = (y - c • z) + (c • z - z) by abel]
      linarith [norm_add_le (y - c • z) (c • z - z)]
    · rw [Metric.mem_closedBall, dist_zero_right, show y = (y - c • z) + c • z by abel]
      linarith [norm_add_le (y - c • z) (c • z)]

/-- **Joint Standing-Hypothesis Non-Vacuity**: an explicit, non-degenerate, genuinely expansive
(`M² / λ_min(Σ̃_Υ) = 10/9 > 1`) PnP instance on `(n = 3, r = 2, m = 2)` satisfying all standing
hypotheses (`NoiseCovModel`, `SupportsInCompact`, `SupportedInV`, `RangeBInV`, `(B * A).PosSemidef`,
`S_E.PosDef`), Assumption (A-7'), uniform conical singular-value and Rayleigh contraction bounds,
a uniform density lower bound `c = π⁻¹`, and Ahlfors local volume regularity
`(c_S = 1/4, δ₀ = 1)`. -/
theorem joint_standing_assumptions_nonvacuous :
    let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
    let S_Υ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(9 / 10 : ℝ), 9 / 10, 0]
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let X : Set (EuclideanSpace ℝ (Fin 3)) := P.toEuclideanLin '' B₂
    let M : ℝ := 1
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict B₂).map P.toEuclideanLin
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![(1 : ℝ), 0, 0; 0, 1 / 2, 0]
    let B : Matrix (Fin 3) (Fin 2) ℝ := P
    let S_E : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsProbabilityMeasure μ ∧
      SupportsInCompact X M μ ∧
      NoiseCovModel P S_Υ ∧
      SupportedInV P μ ∧
      RangeBInV P B ∧
      (B * A).PosSemidef ∧
      S_E.PosDef ∧
      μ.support = X ∧
      1 < M ^ 2 / lambdaMin (reducedCov P S_Υ) ∧
      (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty ∧
      (∀ z ∈ parallelSubspace (convexHull ℝ μ.support), (B * A).toEuclideanLin z = 0 → z = 0) ∧
      0 < unifMinSingVal (B * A) μ.support ∧
      0 < unifMinRayleigh (B * A) μ.support ∧
      (∀ x ∈ μ.support,
        (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty ∧
        (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
          (B * A).toEuclideanLin z = 0 → z = 0) ∧
        conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
          (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ)) ∧
        conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
          (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / M ^ 4) ^ (-(1 / 2 : ℝ))) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet U →
        U ⊆ Pᵀ.toEuclideanLin '' μ.support →
        ENNReal.ofReal Real.pi⁻¹ * volume U ≤ μ.map Pᵀ.toEuclideanLin U) ∧
      (∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ENNReal.ofReal (1 / 4 : ℝ) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) ≤
          volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support)) := by
  dsimp only
  set P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  set S_Υ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(9 / 10 : ℝ), 9 / 10, 0]
  set B₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set X : Set (EuclideanSpace ℝ (Fin 3)) := P.toEuclideanLin '' B₂
  set μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict B₂).map P.toEuclideanLin
  set A : Matrix (Fin 2) (Fin 3) ℝ := !![(1 : ℝ), 0, 0; 0, 1 / 2, 0]
  set B : Matrix (Fin 3) (Fin 2) ℝ := P
  set S_E : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hP_app : ∀ u, (P.toEuclideanLin u) 0 = u 0 ∧ (P.toEuclideanLin u) 1 = u 1 ∧
      (P.toEuclideanLin u) 2 = 0 := fun u ↦ nonvacuity_P_apply P rfl u
  have hP_orth : IsOrthonormalCols P := by
    rw [isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hP_cont : Continuous P.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hPt_cont : Continuous Pᵀ.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have hsubV_iff : ∀ z : EuclideanSpace ℝ (Fin 3), z ∈ subspaceV P ↔ z 2 = 0 := by
    intro z; rw [mem_subspaceV_iff]; constructor
    · rintro ⟨u, rfl⟩; exact (hP_app u).2.2
    · intro hz; refine ⟨WithLp.toLp 2 ![z 0, z 1], ?_⟩
      ext i; fin_cases i
      · exact (hP_app _).1
      · exact (hP_app _).2.1
      · exact (hP_app _).2.2.trans hz.symm
  have hS_tilde_eq : reducedCov P S_Υ = Matrix.diagonal ![(9 / 10 : ℝ), 9 / 10] := by
    rw [reducedCov_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, S_Υ, Matrix.mul_apply, Fin.sum_univ_three]
  have hNoise : NoiseCovModel P S_Υ := by
    refine (noiseCovModel_iff P S_Υ).mpr ⟨by norm_num, hP_orth,
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
    · ext z; rw [LinearMap.mem_range, hsubV_iff]; constructor
      · rintro ⟨w, rfl⟩; rw [toEuclideanLin_diagonal_apply]; simp
      · intro hz
        refine ⟨WithLp.toLp 2 ![(10 / 9 : ℝ) * z 0, (10 / 9) * z 1, 0], ?_⟩
        ext i; fin_cases i <;> rw [toEuclideanLin_diagonal_apply]
        · simp; ring
        · simp; ring
        · simp only [Fin.reduceFinMk, Fin.isValue, cons_val, mul_zero]; exact hz.symm
    · rw [hS_tilde_eq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_comp : IsCompact X := (isCompact_closedBall 0 1).image hP_cont
  have hvolB₂ : volume B₂ = ENNReal.ofReal Real.pi := by
    rw [show B₂ = Metric.closedBall 0 1 from rfl, volume_closedBall_fin2 0 zero_le_one]
    norm_num
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply hP_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvolB₂]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top
  have hSuppX : SupportsInCompact X 1 μ := by
    refine (supportsInCompact_iff X 1 μ).mpr ⟨hX_comp, zero_lt_one, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [norm_toEuclideanLin_of_isOrthonormalCols hP_orth]
      simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hu
    · have hcompl : MeasurableSet Xᶜ := hX_comp.isClosed.measurableSet.compl
      have hempty : P.toEuclideanLin ⁻¹' Xᶜ ∩ B₂ = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hnot hu ↦ hnot ⟨u, hu, rfl⟩
      rw [Measure.map_apply hP_cont.measurable hcompl, smul_apply, smul_eq_mul,
        Measure.restrict_apply (hcompl.preimage hP_cont.measurable), hempty, measure_empty,
        mul_zero]
  have hsupp_eq : μ.support = X := by
    refine Set.Subset.antisymm hSuppX.support_subset ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra hnot
    obtain ⟨U, hU_nhds, hμU⟩ := Measure.notMem_support_iff_exists.mp hnot
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let η : ℝ := min (1 / 4 : ℝ) (ε / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
    have hη_le_eps : η ≤ ε / 4 := min_le_right _ _
    let w : EuclideanSpace ℝ (Fin 2) := (1 - η) • u
    have hu_norm : ‖u‖ ≤ 1 := by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hu
    have hw_unit : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg u]
    have hw_ball : w ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_eq_norm, show w - u = (-η) • u by dsimp [w]; module,
        norm_smul, norm_neg, Real.norm_of_nonneg hη_pos.le]
      nlinarith
    have hpre_sub : Metric.ball u ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        P.toEuclideanLin ⁻¹' Metric.ball (P.toEuclideanLin u) ε ∩ B₂ := by
      rintro v ⟨hvu, hv1⟩
      refine ⟨?_, Metric.ball_subset_closedBall hv1⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub,
        norm_toEuclideanLin_of_isOrthonormalCols hP_orth]
      simpa [Metric.mem_ball, dist_eq_norm] using hvu
    have hvol_pos : 0 < volume (Metric.ball u ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume ⟨w, hw_ball, hw_unit⟩
    have hμ_pos : 0 < μ U := calc
      (0 : ℝ≥0∞) < (ENNReal.ofReal Real.pi)⁻¹ *
          volume (Metric.ball u ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ne_of_gt hvol_pos)
      _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          volume (P.toEuclideanLin ⁻¹' Metric.ball (P.toEuclideanLin u) ε ∩ B₂) := by gcongr
      _ = μ (Metric.ball (P.toEuclideanLin u) ε) := by
          rw [Measure.map_apply hP_cont.measurable Metric.isOpen_ball.measurableSet, smul_apply,
            smul_eq_mul, Measure.restrict_apply
              (Metric.isOpen_ball.measurableSet.preimage hP_cont.measurable)]
      _ ≤ μ U := measure_mono hball
    rw [hμU] at hμ_pos; exact lt_irrefl 0 hμ_pos
  have hconv_eq : convexHull ℝ μ.support = X := by
    rw [hsupp_eq, convexHull_eq_self.mpr
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_image P.toEuclideanLin)]
  have hX_subV : X ⊆ (subspaceV P : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨u, _, rfl⟩; exact toEuclideanLin_mem_subspaceV P u
  have hV : SupportedInV P μ := by rw [supportedInV_iff, hconv_eq]; exact hX_subV
  have hRangeB : RangeBInV P B := by rw [rangeBInV_iff, subspaceV_def]
  have hBA_eq : B * A = Matrix.diagonal ![1, (1 / 2 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, P, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA_psd : (B * A).PosSemidef := by
    rw [hBA_eq]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSE_pd : S_E.PosDef := Matrix.PosDef.one
  have hExp : 1 < (1 : ℝ) ^ 2 / lambdaMin (reducedCov P S_Υ) := by
    rw [hS_tilde_eq, lambdaMin_diagonal_fin2 le_rfl]; norm_num
  have h0_mem_X : (0 : EuclideanSpace ℝ (Fin 3)) ∈ X :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩
  have hA7_1 : (μ.support ∩ relativeInterior (convexHull ℝ μ.support)).Nonempty := by
    refine ⟨0, by rwa [hsupp_eq], ?_⟩
    rw [hconv_eq, mem_relativeInterior_iff]
    refine ⟨h0_mem_X, 1, zero_lt_one, fun y hy_aff hy_norm ↦ ?_⟩
    have hyV : y ∈ subspaceV P :=
      (affineSpan_le (Q := (subspaceV P).toAffineSubspace)).mpr hX_subV hy_aff
    rcases (mem_subspaceV_iff P y).mp hyV with ⟨u, rfl⟩
    refine ⟨u, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_toEuclideanLin_of_isOrthonormalCols hP_orth]
    exact le_of_lt (by simpa [sub_zero] using hy_norm)
  have hBA_injV : ∀ z ∈ subspaceV P, (B * A).toEuclideanLin z = 0 → z = 0 := by
    intro z hzV hz
    have hz2 : z 2 = 0 := (hsubV_iff z).mp hzV
    rw [hBA_eq] at hz
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hz
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hz
    simp only [toEuclideanLin_diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, one_mul] at h0 h1
    ext i; fin_cases i
    · exact h0
    · change z 1 = 0; linarith
    · exact hz2
  have hA7_2 : ∀ z ∈ parallelSubspace (convexHull ℝ μ.support),
      (B * A).toEuclideanLin z = 0 → z = 0 := fun z hz_par hz ↦ by
    have hpar_le : parallelSubspace (convexHull ℝ μ.support) ≤ subspaceV P := by
      rw [parallelSubspace_def, hconv_eq]
      exact le_trans (AffineSubspace.direction_le (affineSpan_le.mpr hX_subV))
        (Submodule.toAffineSubspace_direction (subspaceV P)).le
    exact hBA_injV z (hpar_le hz_par) hz
  have hBA_max : lambdaMax (B * A) = 1 := by
    rw [hBA_eq]; exact nonvacuity_lambdaMax_diag_fin3
  have hrpow_gt :
      (2 : ℝ) < (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / (1 : ℝ) ^ 4) ^ (-(1 / 2 : ℝ)) := by
    rw [hS_tilde_eq, lambdaMin_diagonal_fin2 le_rfl,
      show (1 : ℝ) - (9 / 10 : ℝ) ^ 2 / 1 ^ 4 = 19 / 100 by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (2 : ℝ) = ((1 / 2 : ℝ))⁻¹ by norm_num,
      lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcone_sub : ∀ x ∈ μ.support, convexTangentCone (convexHull ℝ μ.support) x ⊆
      (subspaceV P : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx ↦ by
    rw [convexTangentCone_def]
    refine closure_minimal ?_ (Submodule.isClosed_of_finiteDimensional (subspaceV P))
    rintro _ ⟨t, _, y, hy, rfl⟩
    exact (subspaceV P).smul_mem t ((subspaceV P).sub_mem (((supportedInV_iff P μ).mp hV) hy)
      (((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support hx)))
  have hcone_ne : ∀ x ∈ μ.support,
      (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0
      let e₀₃ : EuclideanSpace ℝ (Fin 3) := P.toEuclideanLin (WithLp.toLp 2 ![1, 0])
      refine ⟨e₀₃, ?_, ?_⟩
      · rw [convexTangentCone_def]
        exact subset_closure ⟨1, zero_le_one, e₀₃, subset_convexHull ℝ μ.support (by
          rw [hsupp_eq]; refine ⟨WithLp.toLp 2 ![1, 0], ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
            one_pow, norm_sq_fin2]; simp), by simp⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_toEuclideanLin_of_isOrthonormalCols hP_orth,
          ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_fin2]; simp
    · refine ⟨‖x‖⁻¹ • (0 - x), ?_, ?_⟩
      · rw [convexTangentCone_def]
        exact subset_closure ⟨‖x‖⁻¹, inv_nonneg.mpr (norm_nonneg x), 0,
          subset_convexHull ℝ μ.support (by rwa [hsupp_eq]), rfl⟩
      · rw [Metric.mem_sphere, dist_zero_right, zero_sub, norm_smul, norm_neg,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hsub_sph : ∀ x ∈ μ.support, ∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x ∩
      Metric.sphere 0 1, (z 0) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0 := by
    intro x hx z ⟨hzK, hzs⟩
    have hz2 : z 2 = 0 := (hsubV_iff z).mp (hcone_sub x hx hzK)
    rw [Metric.mem_sphere, dist_zero_right] at hzs
    have h3 := norm_sq_fin3 z
    rw [hzs, one_pow, hz2, zero_pow two_ne_zero, add_zero] at h3
    exact ⟨h3.symm, hz2⟩
  have hsing_lb : ∀ x ∈ μ.support,
      1 / 2 ≤ conicalMinSingVal (B * A) (convexTangentCone (convexHull ℝ μ.support) x) := by
    intro x hx; rw [conicalMinSingVal_def]
    obtain ⟨u, hu⟩ := hcone_ne x hx
    refine le_csInf ⟨‖(B * A).toEuclideanLin u‖, u, hu, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hsq, hz2⟩ := hsub_sph x hx z hz
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), norm_sq_fin3, hBA_eq]
    simp only [toEuclideanLin_diagonal_apply]
    simp [hz2]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hray_lb : ∀ x ∈ μ.support,
      1 / 2 ≤ conicalMinRayleigh (B * A) (convexTangentCone (convexHull ℝ μ.support) x) := by
    intro x hx; rw [conicalMinRayleigh_def]
    obtain ⟨u, hu⟩ := hcone_ne x hx
    refine le_csInf ⟨⟪(B * A).toEuclideanLin u, u⟫, u, hu, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hsq, hz2⟩ := hsub_sph x hx z hz
    rw [hBA_eq, inner_diagonal_toEuclideanLin_self, Fin.sum_univ_three]
    simp [hz2]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hunif_sing : 0 < unifMinSingVal (B * A) μ.support := by
    rw [unifMinSingVal_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
    exact le_csInf ⟨_, 0, by rwa [hsupp_eq], rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hsing_lb x hx
  have hunif_ray : 0 < unifMinRayleigh (B * A) μ.support := by
    rw [unifMinRayleigh_def]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ?_
    exact le_csInf ⟨_, 0, by rwa [hsupp_eq], rfl⟩ fun _ ⟨x, hx, h⟩ ↦ h ▸ hray_lb x hx
  have hconical_all : ∀ x ∈ μ.support,
      (convexTangentCone (convexHull ℝ μ.support) x ∩ Metric.sphere 0 1).Nonempty ∧
      (∀ z ∈ convexTangentCone (convexHull ℝ μ.support) x,
        (B * A).toEuclideanLin z = 0 → z = 0) ∧
      conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / (1 : ℝ) ^ 4) ^ (-(1 / 2 : ℝ)) ∧
      conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) <
        (1 - lambdaMin (reducedCov P S_Υ) ^ 2 / (1 : ℝ) ^ 4) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hκ_le : conicalCondNum (B * A) (convexTangentCone (convexHull ℝ μ.support) x) ≤ 2 := by
      rw [conicalCondNum_def, hBA_max, show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (hsing_lb x hx)
    have hκRE_le : conicalCondNumRE (B * A) (convexTangentCone (convexHull ℝ μ.support) x) ≤
        2 := by
      rw [conicalCondNumRE_def, hBA_max, show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (hray_lb x hx)
    exact ⟨hcone_ne x hx, fun z hz ↦ hBA_injV z (hcone_sub x hx hz),
      lt_of_le_of_lt hκ_le hrpow_gt, lt_of_le_of_lt hκRE_le hrpow_gt⟩
  have hPt_comp : Pᵀ.toEuclideanLin ∘ P.toEuclideanLin = id :=
    funext (toEuclideanLin_transpose_mul_self hP_orth)
  have himg_eq : Pᵀ.toEuclideanLin '' μ.support = B₂ := by
    rw [hsupp_eq]; dsimp only [X]; rw [← Set.image_comp, hPt_comp, Set.image_id]
  have hdens : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet U →
      U ⊆ Pᵀ.toEuclideanLin '' μ.support →
      ENNReal.ofReal Real.pi⁻¹ * volume U ≤ μ.map Pᵀ.toEuclideanLin U := by
    intro U hU_meas hU_sub
    rw [himg_eq] at hU_sub
    have hmap_eq : μ.map Pᵀ.toEuclideanLin = (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict B₂ := by
      rw [show μ = ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict B₂).map P.toEuclideanLin from rfl,
        Measure.map_map hPt_cont.measurable hP_cont.measurable, hPt_comp, Measure.map_id]
    rw [hmap_eq, smul_apply, smul_eq_mul, Measure.restrict_apply hU_meas,
      Set.inter_eq_left.mpr hU_sub, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  have hreg : ∀ z ∈ Pᵀ.toEuclideanLin '' μ.support, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ENNReal.ofReal (1 / 4 : ℝ) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) ≤
        volume (Metric.closedBall z δ ∩ Pᵀ.toEuclideanLin '' μ.support) := by
    intro z hz δ hδ0 hδ1
    rw [himg_eq] at hz ⊢
    have hz_norm : ‖z‖ ≤ 1 := by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hz
    let w : EuclideanSpace ℝ (Fin 2) := if ‖z‖ ≤ δ / 2 then z else (1 - (δ / 2) / ‖z‖) • z
    have hvol_w : volume (Metric.closedBall w (δ / 2)) =
        ENNReal.ofReal (1 / 4 : ℝ) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ) := by
      rw [volume_closedBall_fin2 w (half_pos hδ0).le, volume_closedBall_fin2 0 hδ0.le,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [← hvol_w]
    exact measure_mono (nonvacuity_ahlfors_ball_subset hz_norm hδ0 hδ1)
  exact ⟨hprob, hSuppX, hNoise, hV, hRangeB, hBA_psd, hSE_pd, hsupp_eq, hExp, hA7_1, hA7_2,
    hunif_sing, hunif_ray, hconical_all, hdens, hreg⟩

end NonVacuity

end

end Papers.arxiv_2607_29525

end
