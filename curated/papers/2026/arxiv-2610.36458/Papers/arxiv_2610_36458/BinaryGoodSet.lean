module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Gaucher, Ephraim Linder, Adam Smith,
   Jonathan Ullman, Lydia Zakynthinou, "A Simple Presentation of Robust Membership Inference
   Attacks", arXiv:2610.36458 (v1), https://arxiv.org/abs/2610.36458v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36458.BinaryMoments

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Null Score Tails, Covariance Concentration, and Good Realizations (`arXiv:2610.36458v1`)

This module formalizes the in-sample score decomposition, null-case (`OUT`) Hoeffding bounds,
empirical covariance spectral-norm concentration, and good-realization set probability and
moment estimates in the Uniform--Bernoulli model from Section `\label{sec:binary}` of Gaucher,
Linder, Smith, Ullman, and Zakynthinou (`arXiv:2610.36458v1`), under standard Lean axioms.

## Main declarations

- **Score decomposition (`eq:binary-score-decomp`)**: `binary_in_score_decomp`.
- **Null-case bounds (`lem:binary-out`)**: `binary_out_posPart_integral_le`,
  `binary_out_tail_le`.
- **Empirical covariance (`fact:binary-covariance`)**: `binaryCovConst`,
  `binary_empCov_opNorm_tail_le_const`, `binary_empCov_opNorm_tail_le`.
- **Good set and moments (`def:binary-good`, `lem:binary-good`)**: `binaryGoodSet`,
  `measurable_empCov_boolVec_opNorm_fst`, `measurableSet_binaryGoodSet`,
  `binaryGoodSet_prob_and_moments`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36458

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### In-sample binary score decomposition (`eq:binary-score-decomp`) -/

section ScoreDecomp

/-- Exact decomposition of the average in-sample score when clipping is inactive
(`eq:binary-score-decomp`). -/
theorem binary_in_score_decomp {n d : ℕ} (hn : 0 < n) {α κ : ℝ}
    (p a : EuclideanSpace ℝ (Fin d)) (ha : ‖a - p‖ ≤ α * √d) (x : Fin n → (Fin d → Bool)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, score α p a (boolVec (x i)) =
      ‖p - binaryPosteriorMean κ x‖ ^ 2 -
        ⟪a - binaryPosteriorMean κ x, p - binaryPosteriorMean κ x⟫_ℝ +
        ⟪a - p, sampleMean (fun i ↦ boolVec (x i)) - binaryPosteriorMean κ x⟫_ℝ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [score_eq_inner_of_norm_le ha, ← inner_sum, ← real_inner_smul_right]
  have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, (boolVec (x i) - p) =
      sampleMean (fun i ↦ boolVec (x i)) - p := by
    rw [Finset.sum_sub_distrib, smul_sub, ← sampleMean_def, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, show (n : ℕ) • p = (n : ℝ) • p from by ext j; simp, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  let m := binaryPosteriorMean κ x
  rw [havg, show sampleMean (fun i ↦ boolVec (x i)) - p =
      (sampleMean (fun i ↦ boolVec (x i)) - m) - (p - m) by abel, inner_sub_right,
    show ⟪a - p, p - m⟫_ℝ = ⟪a - m, p - m⟫_ℝ - ‖p - m‖ ^ 2 by
      rw [show a - p = (a - m) - (p - m) by abel, inner_sub_left, real_inner_self_eq_norm_sq]]
  ring

end ScoreDecomp

/-! ### Binary null-case Hoeffding bounds (`lem:binary-out`) -/

section BinaryOut

private lemma hasSubgaussianMGF_inner_boolVec_sub {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d)) :
    HasSubgaussianMGF (fun z : Fin d → Bool ↦ ⟪w, boolVec z - p⟫_ℝ) (‖w‖₊ ^ 2 / 4)
      (bernoulliVecMeasure p) := by
  let ν : Fin d → Measure Bool := fun j ↦
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (p j))
  let Y : Fin d → (Fin d → Bool) → ℝ := fun j z ↦ w j * (boolVec z j - p j)
  have hY_indep : iIndepFun Y (bernoulliVecMeasure p) := by
    rw [bernoulliVecMeasure_def]
    exact iIndepFun_pi (X := fun j (b : Bool) ↦ w j * ((if b then (1 : ℝ) else 0) - p j))
      (μ := ν) fun _ ↦ Measurable.of_discrete.aemeasurable
  have hY_subG (j : Fin d) :
      HasSubgaussianMGF (fun z ↦ boolVec z j - p j) (1 / 4 : ℝ≥0) (bernoulliVecMeasure p) := by
    have hmean : ∫ z : Fin d → Bool, (boolVec z j - p j) ∂bernoulliVecMeasure p = 0 := by
      let g₀ : Bool → ℝ := fun b ↦ (if b = true then 1 else 0) - p j
      rw [bernoulliVecMeasure_def]; change ∫ z : Fin d → Bool, g₀ (z j) ∂Measure.pi ν = 0
      rw [← integral_map (f := g₀) (φ := fun z : Fin d → Bool ↦ z j)
          (measurable_pi_apply j).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        (measurePreserving_eval ν j).map_eq, integral_bernoulliMeasure,
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hp j))]
      simp only [g₀, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]; ring
    exact (by ext; norm_num [show (1 - p j) - (-p j) = 1 by ring] :
        (‖(1 - p j) - (-p j)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0)) ▸
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero Measurable.of_discrete.aemeasurable
        (ae_of_all _ fun z ↦ by simp only [Set.mem_Icc, boolVec_apply]; cases z j <;> simp) hmean
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.univ)
    (c := fun j ↦ NNReal.mk ((w j) ^ 2) (sq_nonneg _) * (1 / 4 : ℝ≥0))
    fun j _ ↦ (hY_subG j).const_mul (w j)
  rwa [show (fun z : Fin d → Bool ↦ ∑ j : Fin d, Y j z) = fun z ↦ ⟪w, boolVec z - p⟫_ℝ from by
      ext z; simp [Y, PiLp.inner_apply, mul_comm],
    show (∑ j : Fin d, NNReal.mk ((w j) ^ 2) (sq_nonneg _) * (1 / 4 : ℝ≥0)) = ‖w‖₊ ^ 2 / 4 from
      NNReal.coe_injective (by
        simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_pow,
          coe_nnNorm, NNReal.coe_ofNat, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
          Real.norm_eq_abs, sq_abs]; norm_num; ring)] at hsum

/-- First moment of the positive part of `score` under the $\mathrm{OUT}$ law (`lem:binary-out`). -/
theorem binary_out_posPart_integral_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ z, max (score α p a (boolVec z)) 0 ∂bernoulliVecMeasure p ≤ α * √d / 2 := by
  let w := l2Clip (α * √d) (a - p); let S : (Fin d → Bool) → ℝ := fun z ↦ score α p a (boolVec z)
  have hsubG : HasSubgaussianMGF S (‖w‖₊ ^ 2 / 4) (bernoulliVecMeasure p) := by
    simpa only [S, score_def] using hasSubgaussianMGF_inner_boolVec_sub hp w
  have hsq_le : ∫ z, S z ^ 2 ∂bernoulliVecMeasure p ≤ (α * √d / 2) ^ 2 :=
    hsubG.integral_sq_le.trans <| by
      rw [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, NNReal.coe_ofNat]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (norm_l2Clip_le (by positivity) _) 2) (by norm_num)).trans_eq (by ring)
  have hmem : MemLp S 2 (bernoulliVecMeasure p) := hsubG.memLp 2
  have hS_int : Integrable (fun z ↦ |S z|) (bernoulliVecMeasure p) :=
    (hmem.integrable one_le_two).abs
  have hpos_int : Integrable (fun z ↦ max (S z) 0) (bernoulliVecMeasure p) :=
    hS_int.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hmem.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  let m : ℝ := ∫ z, |S z| ∂bernoulliVecMeasure p
  have hm_sq : m ^ 2 ≤ ∫ z, S z ^ 2 ∂bernoulliVecMeasure p := by
    have hnn : 0 ≤ ∫ z, (|S z| - m) ^ 2 ∂bernoulliVecMeasure p :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_int : Integrable (fun z ↦ S z ^ 2 - 2 * m * |S z|) (bernoulliVecMeasure p) :=
      hmem.integrable_sq.sub (hS_int.const_mul (2 * m))
    rw [show (fun z ↦ (|S z| - m) ^ 2) = fun z ↦ S z ^ 2 - 2 * m * |S z| + m ^ 2 from by
        ext z; rw [sub_sq, sq_abs]; ring,
      integral_add hsub_int (integrable_const _),
      integral_sub hmem.integrable_sq (hS_int.const_mul (2 * m)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    dsimp only [m] at hnn; linarith
  exact (integral_mono hpos_int hS_int fun z ↦ max_le (le_abs_self _) (abs_nonneg _)).trans
    ((sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).mp (hm_sq.trans hsq_le))

/-- Exponential Hoeffding tail bound for `score` under the $\mathrm{OUT}$ law (`lem:binary-out`). -/
theorem binary_out_tail_le {d : ℕ} (hd : 0 < d) {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (a : EuclideanSpace ℝ (Fin d)) :
    (bernoulliVecMeasure p).real {z | τ ≤ score α p a (boolVec z)} ≤
      Real.exp (-2 * τ ^ 2 / (α ^ 2 * d)) := by
  let w := l2Clip (α * √d) (a - p)
  have hsubG0 : HasSubgaussianMGF (fun z ↦ score α p a (boolVec z)) (‖w‖₊ ^ 2 / 4)
      (bernoulliVecMeasure p) := by
    simpa only [score_def] using hasSubgaussianMGF_inner_boolVec_sub hp w
  let c : ℝ≥0 := ⟨(α * √d) ^ 2 / 4, by positivity⟩
  have hc_pos : 0 < c := by
    change 0 < (α * √d) ^ 2 / 4
    exact div_pos (pow_pos (mul_pos hα (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))) 2) (by norm_num)
  have hle : ‖w‖₊ ^ 2 / 4 ≤ c := by
    change ‖w‖ ^ 2 / 4 ≤ (α * √d) ^ 2 / 4; gcongr; exact norm_l2Clip_le (by positivity) _
  refine ((hsubG0.mono hle).measure_ge_le_of_pos hc_pos hτ).trans_eq ?_
  congr 1; change -τ ^ 2 / (2 * ((α * √d) ^ 2 / 4)) = -2 * τ ^ 2 / (α ^ 2 * d)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

end BinaryOut

/-! ### Empirical covariance spectral-norm concentration (`fact:binary-covariance`) -/

section BinaryCovariance

/-- Explicit universal constant $C_0 = 12$ in the binary empirical covariance bound. -/
@[expose] def binaryCovConst : ℝ := 12
/-- Unfolding formula for `binaryCovConst`. -/
lemma binaryCovConst_def : binaryCovConst = 12 := rfl

private lemma dotProduct_centeredMatrix_mulVec {n d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (x : Fin n → (Fin d → Bool)) (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    dotProduct u.ofLp ((Matrix.of fun j i ↦ boolVec (x i) j - p j) *ᵥ v.ofLp) =
      ∑ i : Fin n, v i * ⟪u, boolVec (x i) - p⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasSubgaussianMGF_pi_eval_inner_boolVec_sub {n d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    HasSubgaussianMGF (fun x : Fin n → (Fin d → Bool) ↦ ⟪u, boolVec (x i) - p⟫_ℝ)
      (‖u‖₊ ^ 2 / 4) (Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p) :=
  HasSubgaussianMGF.of_map (μ := Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p)
    (Y := Function.eval i) (X := fun z : Fin d → Bool ↦ ⟪u, boolVec z - p⟫_ℝ)
    (measurable_pi_apply i).aemeasurable
    ((measurePreserving_eval (fun _ : Fin n ↦ bernoulliVecMeasure p) i).map_eq.symm ▸
      hasSubgaussianMGF_inner_boolVec_sub hp u)

/-- Explicit operator-norm tail bound for `empCov` under
`Measure.pi (fun _ ↦ bernoulliVecMeasure p)` with `binaryCovConst = 12` (`fact:binary-covariance`).
-/
theorem binary_empCov_opNorm_tail_le_const {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d)
    (p : EuclideanSpace ℝ (Fin d)) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p).real
        {x | binaryCovConst * d / n <
          ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-d) := by
  classical
  let μ : Measure (Fin n → (Fin d → Bool)) := Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p
  let η : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hη0 : η ≠ 0 := ne_of_gt (show (0 : ℝ≥0) < η by change (0 : ℝ) < 1 / 4; norm_num)
  have hη_lt : η < (1 / 2 : ℝ≥0) := by change (1 / 4 : ℝ) < 1 / 2; norm_num
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace d hη0
  obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace n hη0
  let U : (Fin n → (Fin d → Bool)) → Matrix (Fin d) (Fin n) ℝ :=
    fun x ↦ Matrix.of fun j i ↦ boolVec (x i) j - p j
  have hcov_eq (x : Fin n → (Fin d → Bool)) :
      empCov p (fun i ↦ boolVec (x i)) = (n : ℝ)⁻¹ • (U x * (U x)ᵀ) := by
    ext j k; simp only [empCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, PiLp.sub_apply, smul_eq_mul]
  let M : ℝ := √(3 * d); have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsub : {x : Fin n → (Fin d → Bool) | binaryCovConst * d / n <
        ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖} ⊆
      ⋃ u ∈ N₁, ⋃ v ∈ N₂, {x | M ≤ |dotProduct u.ofLp (U x *ᵥ v.ofLp)|} := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← Matrix.spectralNorm_def, hcov_eq x, Matrix.spectralNorm_smul,
      Matrix.spectralNorm_mul_transpose_self, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      binaryCovConst_def] at hx
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, not_le] at hnot
    have hU_le : Matrix.spectralNorm (U x) ≤ 2 * M := by
      have hnet := ProbabilityTheory.spectralNorm_le_of_isCover_sphere (U x) hη_lt hM0
        (hN₁_sub.trans Metric.sphere_subset_closedBall) hN₁_cov hN₂_cov
        fun u hu v hv ↦ (hnot u hu v hv).le
      rwa [show (1 - 2 * (η : ℝ))⁻¹ = 2 by change (1 - 2 * (1 / 4 : ℝ))⁻¹ = 2; norm_num] at hnet
    have hsq1 := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hU_le 2
    rw [mul_pow, show M ^ 2 = 3 * d from Real.sq_sqrt (by positivity)] at hsq1
    linarith [(mul_le_mul_of_nonneg_left hsq1 (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring :
      (n : ℝ)⁻¹ * (2 ^ 2 * (3 * d)) = 12 * d / n)]
  have hpair (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ N₁) (v : EuclideanSpace ℝ (Fin n))
      (hv : v ∈ N₂) :
      μ.real {x | M ≤ |dotProduct u.ofLp (U x *ᵥ v.ofLp)|} ≤ 2 * Real.exp (-6 * d) := by
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN₁_sub hu)
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hN₂_sub hv)
    let Y : Fin n → (Fin n → (Fin d → Bool)) → ℝ := fun i x ↦ v i * ⟪u, boolVec (x i) - p⟫_ℝ
    have hY_indep : iIndepFun Y μ :=
      iIndepFun_pi (X := fun i (z : Fin d → Bool) ↦ v i * ⟪u, boolVec z - p⟫_ℝ)
        (μ := fun _ : Fin n ↦ bernoulliVecMeasure p) fun _ ↦ Measurable.of_discrete.aemeasurable
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.univ)
      (c := fun i ↦ NNReal.mk ((v i) ^ 2) (sq_nonneg _) * (‖u‖₊ ^ 2 / 4))
      fun i _ ↦ (hasSubgaussianMGF_pi_eval_inner_boolVec_sub hp u i).const_mul (v i)
    have hcEq : (∑ i : Fin n, NNReal.mk ((v i) ^ 2) (sq_nonneg _) * (‖u‖₊ ^ 2 / 4)) =
        (1 / 4 : ℝ≥0) := NNReal.coe_injective (by
      have hsu : ‖u‖ ^ 2 = 1 := by simp [hu1]
      have hsv : (∑ i : Fin n, (v i) ^ 2) = 1 := by
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hv1] using
          (EuclideanSpace.norm_sq_eq v).symm
      simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_pow,
        coe_nnNorm, NNReal.coe_ofNat, ← Finset.sum_mul, hsu, hsv, one_mul]; norm_num)
    rw [show (fun x ↦ ∑ i : Fin n, Y i x) = fun x ↦ dotProduct u.ofLp (U x *ᵥ v.ofLp) from
      funext fun x ↦ (dotProduct_centeredMatrix_mulVec p x u v).symm, hcEq] at hsum
    refine (hsum.measure_abs_ge_le (by norm_num : (0 : ℝ≥0) < 1 / 4) hM0).trans_eq ?_
    congr 2; rw [show (↑(1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num,
      show M ^ 2 = 3 * d from Real.sq_sqrt (by positivity)]; ring
  rw [show (1 + 2 / (η : ℝ)) = 9 by change 1 + 2 / (1 / 4 : ℝ) = 9; norm_num] at hN₁_card hN₂_card
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp5 : (81 : ℝ) ≤ Real.exp 5 :=
    ((by norm_num : (81 : ℝ) ≤ 2.7 ^ 5).trans (pow_le_pow_left₀ (by norm_num) h27 5)).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num)
  have h81 : (81 : ℝ) ^ d * Real.exp (-5 * d) ≤ 1 := by
    calc (81 : ℝ) ^ d * Real.exp (-5 * d) = ((81 : ℝ) / Real.exp 5) ^ d := by
          rw [show (-5 : ℝ) * d = -(5 * d) by ring, Real.exp_neg,
            show (5 : ℝ) * d = (d : ℕ) * (5 : ℝ) by ring, Real.exp_nat_mul, ← inv_pow, ← mul_pow,
            div_eq_mul_inv]
      _ ≤ 1 ^ d := pow_le_pow_left₀ (by positivity) ((div_le_one (Real.exp_pos 5)).mpr hexp5) d
      _ = 1 := one_pow d
  have hpow9 : (9 : ℝ) ^ n ≤ 9 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  calc μ.real {x | binaryCovConst * d / n <
          ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖}
      ≤ μ.real (⋃ u ∈ N₁, ⋃ v ∈ N₂, {x | M ≤ |dotProduct u.ofLp (U x *ᵥ v.ofLp)|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ N₁, μ.real (⋃ v ∈ N₂, {x | M ≤ |dotProduct u.ofLp (U x *ᵥ v.ofLp)|}) :=
        measureReal_biUnion_finset_le N₁ _
    _ ≤ ∑ u ∈ N₁, ∑ v ∈ N₂, μ.real {x | M ≤ |dotProduct u.ofLp (U x *ᵥ v.ofLp)|} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le N₂ _
    _ ≤ ∑ _ ∈ N₁, ∑ _ ∈ N₂, 2 * Real.exp (-6 * d) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpair u hu v hv
    _ = (N₁.card : ℝ) * (N₂.card : ℝ) * (2 * Real.exp (-6 * d)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (9 : ℝ) ^ d * (9 : ℝ) ^ n * (2 * Real.exp (-6 * d)) := by gcongr
    _ ≤ (9 : ℝ) ^ d * (9 : ℝ) ^ d * (2 * Real.exp (-6 * d)) := by gcongr
    _ = 2 * ((81 : ℝ) ^ d * Real.exp (-5 * d)) * Real.exp (-d) := by
        rw [← mul_pow, show (9 : ℝ) * 9 = 81 by norm_num,
          show (-6 : ℝ) * d = -5 * d + -d by ring, Real.exp_add]; ring
    _ ≤ 2 * 1 * Real.exp (-d) := by gcongr
    _ = 2 * Real.exp (-d) := by ring

/-- Universal-constant empirical covariance operator-norm tail bound (`fact:binary-covariance`). -/
theorem binary_empCov_opNorm_tail_le :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ ∀ (n d : ℕ), 0 < n → n ≤ d →
      ∀ p : EuclideanSpace ℝ (Fin d), (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p).real
            {x | C₀ * d / n <
              ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖} ≤
          2 * Real.exp (-c₀ * d) :=
  ⟨binaryCovConst, 1, by norm_num [binaryCovConst], zero_lt_one,
    fun _ _ hn hnd p hp ↦ by simpa using binary_empCov_opNorm_tail_le_const hn hnd p hp⟩

end BinaryCovariance

/-! ### Good binary realizations (`def:binary-good` & `lem:binary-good`) -/

section BinaryGoodSet

/-- Good realization set $G_{\mathrm{bin}}$ for the binary model (`def:binary-good`). -/
@[expose] def binaryGoodSet (n d : ℕ) (α C₀ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)) :=
  {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧ (d : ℝ) / (7 * n) ≤ ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2 ∧
    ⟪q.2 - binaryPosteriorMean 1 q.1.2, q.1.1 - binaryPosteriorMean 1 q.1.2⟫_ℝ ≤
      4 * √((d : ℝ) / n) ∧
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ * d / n}
/-- Unfolding formula for `binaryGoodSet`. -/
lemma binaryGoodSet_def (n d : ℕ) (α C₀ : ℝ) : binaryGoodSet n d α C₀ =
    {q | ‖q.2 - q.1.1‖ ≤ α * √d ∧ (d : ℝ) / (7 * n) ≤ ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2 ∧
      ⟪q.2 - binaryPosteriorMean 1 q.1.2, q.1.1 - binaryPosteriorMean 1 q.1.2⟫_ℝ ≤
        4 * √((d : ℝ) / n) ∧
      ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
        C₀ * d / n} := rfl

/-- Measurability of the empirical covariance operator norm as a function of $(p, x)$. -/
lemma measurable_empCov_boolVec_opNorm_fst (n d : ℕ) :
    Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
      ‖(empCov w.1 (fun i ↦ boolVec (w.2 i))).toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  have hcont (x : Fin n → (Fin d → Bool)) : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
      ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖ := by
    have hsum : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin n, Matrix.vecMulVec (boolVec (x i) - p).ofLp (boolVec (x i) - p).ofLp := by
      refine Finset.univ.induction_on continuous_const fun a s ha hs ↦ ?_
      simp only [Finset.sum_insert ha]
      exact (continuous_pi fun j ↦ continuous_pi fun k ↦
        (continuous_const.sub (PiLp.continuous_apply 2 _ j)).mul
          (continuous_const.sub (PiLp.continuous_apply 2 _ k))).add hs
    simp_rw [empCov_def]
    exact continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp (hsum.const_smul (n : ℝ)⁻¹))
  rw [show (fun w : EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool)) ↦
      ‖(empCov w.1 (fun i ↦ boolVec (w.2 i))).toEuclideanLin.toContinuousLinearMap‖) =
      fun w ↦ ∑ x : Fin n → (Fin d → Bool), if w.2 = x then
        ‖(empCov w.1 (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖ else 0 by
    ext w; simp]
  exact Finset.measurable_sum _ fun x _ ↦ Measurable.ite
    ((measurableSet_singleton x).preimage measurable_snd)
    ((hcont x).measurable.comp measurable_fst) measurable_const

/-- Measurability of `binaryGoodSet n d α C₀`. -/
lemma measurableSet_binaryGoodSet (n d : ℕ) (α C₀ : ℝ) :
    MeasurableSet (binaryGoodSet n d α C₀) := by
  have hm_pm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) ×
      EuclideanSpace ℝ (Fin d) ↦ binaryPosteriorMean 1 q.1.2) :=
    (measurable_binaryPosteriorMean 1).comp measurable_fst.snd
  rw [show binaryGoodSet n d α C₀ =
      ({q | ‖q.2 - q.1.1‖ ≤ α * √d} ∩
        {q | (d : ℝ) / (7 * n) ≤ ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2}) ∩
      ({q | ⟪q.2 - binaryPosteriorMean 1 q.1.2, q.1.1 - binaryPosteriorMean 1 q.1.2⟫_ℝ ≤
          4 * √((d : ℝ) / n)} ∩
        {q | ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
          C₀ * d / n}) from by ext q; simp [binaryGoodSet, and_assoc]]
  exact ((measurableSet_le (measurable_snd.sub measurable_fst.fst).norm measurable_const).inter
    (measurableSet_le measurable_const ((measurable_fst.fst.sub hm_pm).norm.pow_const 2))).inter
    ((measurableSet_le ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((measurable_snd.sub hm_pm).prodMk (measurable_fst.fst.sub hm_pm))) measurable_const).inter
    (measurableSet_le ((measurable_empCov_boolVec_opNorm_fst n d).comp measurable_fst)
      measurable_const))

/-- Good-set probability and score-moment bounds in the Uniform--Bernoulli model
(`lem:binary-good`). -/
theorem binaryGoodSet_prob_and_moments :
    ∃ c C C₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      (∀ (n d : ℕ), 0 < n → n ≤ d → ∀ p : EuclideanSpace ℝ (Fin d),
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (Measure.pi fun _ : Fin n ↦ bernoulliVecMeasure p).real
            {x | C₀ * d / n <
              ‖(empCov p (fun i ↦ boolVec (x i))).toEuclideanLin.toContinuousLinearMap‖} ≤
          2 * Real.exp (-d)) ∧
      ∀ (n d : ℕ), C ≤ n → ∀ α : ℝ, 0 < α → α ≤ 1 / 8 → C * n ≤ d →
        ∀ (A : Kernel (Fin n → (Fin d → Bool)) (EuclideanSpace ℝ (Fin d))), [IsMarkovKernel A] →
          binaryAccuracy n d α 1 A →
          c ≤ (binaryJointMeasure n d 1 A).real (binaryGoodSet n d α C₀) ∧
          ∀ q ∈ binaryGoodSet n d α C₀,
            (c * d / n ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, score α q.1.1 q.2 (boolVec (q.1.2 i)) ∧
             (n : ℝ)⁻¹ * ∑ i : Fin n, score α q.1.1 q.2 (boolVec (q.1.2 i)) ≤
               (n : ℝ)⁻¹ * ∑ i : Fin n, max (score α q.1.1 q.2 (boolVec (q.1.2 i))) 0 ∧
             (n : ℝ)⁻¹ * ∑ i : Fin n, (max (score α q.1.1 q.2 (boolVec (q.1.2 i))) 0) ^ 2 ≤
               C₀ * α ^ 2 * d ^ 2 / n) := by
  refine ⟨1 / 100, 1000000, binaryCovConst, by norm_num, by norm_num, by norm_num [binaryCovConst],
    fun _ _ hn hnd p hp ↦ binary_empCov_opNorm_tail_le_const hn hnd p hp, ?_⟩
  intro n d hn_C α hα_pos hα_le hdn A _ hAcc
  have hn : 0 < n := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; norm_num at hn_C
  have hnd : n ≤ d := by exact_mod_cast (by nlinarith : (n : ℝ) ≤ d)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdn
  let μJ := binaryJointMeasure n d 1 A
  let _ := isProbabilityMeasure_binaryJointMeasure n d one_pos A
  let _ := isProbabilityMeasure_betaPriorMeasure d one_pos
  let Ω := (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) × EuclideanSpace ℝ (Fin d)
  let B₁ : Set Ω := {q | ‖q.2 - q.1.1‖ ≤ α * √d}
  let B₂ : Set Ω := {q | (d : ℝ) / (7 * n) ≤ ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2}
  let B₃ : Set Ω :=
    {q | ⟪q.2 - binaryPosteriorMean 1 q.1.2, q.1.1 - binaryPosteriorMean 1 q.1.2⟫_ℝ ≤
      4 * √((d : ℝ) / n)}
  let B₄ : Set Ω := {q |
    ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ ≤
      binaryCovConst * d / n}
  have hB₁_c : μJ.real B₁ᶜ ≤ 1 / 3 := by
    rw [probReal_compl_eq_one_sub (show MeasurableSet B₁ from
      measurableSet_le (measurable_snd.sub measurable_fst.fst).norm measurable_const)]
    linarith [(binaryAccuracy_iff n d α 1 A).mp hAcc]
  have hB₂_c : μJ.real B₂ᶜ ≤ 1 / 800 := by
    let t : ℝ := d / (84 * (n + 2)); have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hgap : t ≤ (d : ℝ) / (6 * (n + 2)) - (d : ℝ) / (7 * n) := by
      rw [show (d : ℝ) / (6 * (n + 2)) - (d : ℝ) / (7 * n) =
          d * ((n : ℝ) - 12) / (42 * n * (n + 2)) by field_simp; ring,
        show t = d * (n / 2) / (42 * n * (n + 2)) by dsimp only [t]; field_simp; ring]
      gcongr; linarith
    have hsub₂ : B₂ᶜ ⊆ {q | t ≤ |‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2 -
        d * (1 / (2 * (2 * 1 + 1) * (2 * 1 + n)))|} := by
      intro q hq; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₂] at hq
      rw [Set.mem_ofPred_eq, abs_sub_comm,
        show (d : ℝ) * (1 / (2 * (2 * 1 + 1) * (2 * 1 + n))) = d / (6 * (n + 2)) by ring]
      exact (by linarith : t ≤ d / (6 * (n + 2)) - ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2).trans
        (le_abs_self _)
    have hvar_bd : d * (3 / (2 * 1 + n + 3) * (1 / (2 * (2 * 1 + 1) * (2 * 1 + n)))) / t ^ 2 ≤
        1 / 800 := by
      rw [show (d : ℝ) * (3 / (2 * 1 + n + 3) * (1 / (2 * (2 * 1 + 1) * (2 * 1 + n)))) / t ^ 2 =
          (3528 / d) * (((n : ℝ) + 2) / ((n : ℝ) + 5)) by dsimp only [t]; field_simp; ring]
      have hrat : ((n : ℝ) + 2) / ((n : ℝ) + 5) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact (mul_le_of_le_one_right (by positivity) hrat).trans
        ((div_le_div_iff₀ hd_pos (by norm_num)).mpr (by nlinarith))
    exact (measureReal_mono hsub₂ (measure_ne_top μJ _)).trans
      ((binaryJointMeasure_real_norm_sq_sub_posteriorMean_dev_le one_pos A ht_pos).trans hvar_bd)
  have hB₁₃_c : μJ.real (B₁ ∩ B₃ᶜ) ≤ 81 / 4096 := by
    let R : ℝ := (9 / 8 : ℝ) * √d; let t : ℝ := 4 * √((d : ℝ) / n)
    have ht : 0 < t := by dsimp only [t]; positivity
    have hae : ∀ᵐ q ∂μJ, q ∈ B₁ ∩ B₃ᶜ →
        q ∈ {q : Ω | ‖q.2 - binaryPosteriorMean 1 q.1.2‖ ≤ R ∧
          t < ⟪q.2 - binaryPosteriorMean 1 q.1.2, q.1.1 - binaryPosteriorMean 1 q.1.2⟫_ℝ} := by
      filter_upwards [ae_mem_Icc_binaryJointMeasure one_pos A] with q hq ⟨hq1, hq3⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, B₁, B₃] at hq1 hq3
      have hdiff : ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ≤ √d :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ((norm_sq_le_of_coord_abs_le
          fun j ↦ abs_sub_le_one_of_mem_Icc (hq j) (binaryPosteriorMean_mem_Icc one_pos
            q.1.2 j)).trans_eq (by simp [Real.sq_sqrt (Nat.cast_nonneg d)]))
      have htri := (norm_sub_le_norm_sub_add_norm_sub q.2 q.1.1 (binaryPosteriorMean 1 q.1.2)).trans
        (add_le_add hq1 hdiff)
      have hαd : α * √d ≤ (1 / 8 : ℝ) * √d := mul_le_mul_of_nonneg_right hα_le (Real.sqrt_nonneg _)
      exact ⟨by dsimp only [R]; linarith, hq3⟩
    refine ((ENNReal.toReal_mono (measure_ne_top μJ _) (measure_mono_ae hae)).trans
      (binaryJointMeasure_real_inner_posterior_gt_le one_pos A ht)).trans ?_
    rw [show R ^ 2 / (4 * (2 * 1 + n + 1) * t ^ 2) = (81 / 4096) * ((n : ℝ) / (n + 3)) by
      dsimp only [R, t]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
        Real.sq_sqrt (by positivity)]; field_simp; ring]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))
  have hB₄_c : μJ.real B₄ᶜ ≤ 1 / 512 := by
    let S₄ : Set (EuclideanSpace ℝ (Fin d) × (Fin n → (Fin d → Bool))) :=
      {w | binaryCovConst * d / n <
        ‖(empCov w.1 (fun i ↦ boolVec (w.2 i))).toEuclideanLin.toContinuousLinearMap‖}
    have hS₄ : MeasurableSet S₄ :=
      measurableSet_lt measurable_const (measurable_empCov_boolVec_opNorm_fst n d)
    have hae_ev : ∀ᵐ p ∂betaPriorMeasure d 1,
        (binarySampleKernel n d p) (Prod.mk p ⁻¹' S₄) ≤ ENNReal.ofReal (2 * Real.exp (-d)) := by
      filter_upwards [ae_mem_Icc_betaPriorMeasure d one_pos] with p hp
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (binary_empCov_opNorm_tail_le_const hn hnd p hp)
    have henn : μJ B₄ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-d)) := by
      rw [show B₄ᶜ = Prod.fst ⁻¹' S₄ by
          ext q; simp only [B₄, S₄, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le],
        ← Measure.map_apply measurable_fst hS₄, ← Measure.fst,
        map_fst_binaryJointMeasure n d one_pos A, Measure.compProd_apply hS₄]
      exact (lintegral_mono_ae hae_ev).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hreal : μJ.real B₄ᶜ ≤ 2 * Real.exp (-d) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
      rwa [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at hto
    have hexp_d : (1024 : ℝ) ≤ Real.exp d :=
      (by nlinarith : (1024 : ℝ) ≤ (d : ℝ) + 1).trans (Real.add_one_le_exp d)
    calc μJ.real B₄ᶜ ≤ 2 / Real.exp d := by rwa [Real.exp_neg, ← div_eq_mul_inv] at hreal
      _ ≤ 2 / 1024 := by gcongr
      _ = 1 / 512 := by norm_num
  have hcomp_sub : (binaryGoodSet n d α binaryCovConst)ᶜ ⊆ B₁ᶜ ∪ B₂ᶜ ∪ (B₁ ∩ B₃ᶜ) ∪ B₄ᶜ := by
    intro q hq; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    change ¬(q ∈ B₁ ∧ q ∈ B₂ ∧ q ∈ B₃ ∧ q ∈ B₄) at hq; tauto
  have hprob : (1 / 100 : ℝ) ≤ μJ.real (binaryGoodSet n d α binaryCovConst) := by
    have hcompl_le := (measureReal_mono hcomp_sub (measure_ne_top μJ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
    rw [probReal_compl_eq_one_sub (measurableSet_binaryGoodSet n d α binaryCovConst)] at hcompl_le
    linarith
  refine ⟨hprob, fun q ⟨hB1, hB2, hB3, hB4⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have hcs : |⟪q.2 - q.1.1, sampleMean (fun i ↦ boolVec (q.1.2 i)) -
        binaryPosteriorMean 1 q.1.2⟫_ℝ| ≤ α * d / n :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hB1
        (norm_sampleMean_boolVec_sub_binaryPosteriorMean_le_div_n hn zero_le_one q.1.2)
        (norm_nonneg _) (by positivity)).trans_eq (by
          rw [one_mul, show α * √d * (√d / n) = α * (√d) ^ 2 / n by ring,
            Real.sq_sqrt (Nat.cast_nonneg d)]))
    rw [binary_in_score_decomp (κ := 1) hn q.1.1 q.2 hB1 q.1.2]
    let u : ℝ := (d : ℝ) / n; have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hcs_ge : -(1 / 8 : ℝ) * u ≤
        ⟪q.2 - q.1.1, sampleMean (fun i ↦ boolVec (q.1.2 i)) - binaryPosteriorMean 1 q.1.2⟫_ℝ := by
      have had : α * d / n ≤ (1 / 8 : ℝ) * u :=
        (show α * d / n = α * u by dsimp only [u]; ring).symm ▸ mul_le_mul_of_nonneg_right hα_le hu0
      linarith [(abs_le.mp hcs).1]
    have hsq : (1000 : ℝ) ≤ √((d : ℝ) / n) := by
      rw [show (1000 : ℝ) = √(1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
        show (1000 : ℝ) ^ 2 = 1000000 by norm_num]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hn_pos).mpr hdn)
    have hsqrt_le : 4 * √((d : ℝ) / n) ≤ (1 / 250 : ℝ) * u := by
      calc 4 * √((d : ℝ) / n) = 4 * 1000⁻¹ * (1000 * √((d : ℝ) / n)) := by ring
        _ ≤ 4 * 1000⁻¹ * (√((d : ℝ) / n) * √((d : ℝ) / n)) := by gcongr
        _ = (1 / 250 : ℝ) * u := by rw [← sq, Real.sq_sqrt (by positivity)]; dsimp only [u]; ring
    have hB2' : (1 / 7 : ℝ) * u ≤ ‖q.1.1 - binaryPosteriorMean 1 q.1.2‖ ^ 2 :=
      hB2.trans_eq' (by dsimp only [u]; ring)
    have hgap := mul_le_mul_of_nonneg_right (by norm_num : (1 / 100 : ℝ) ≤ 1 / 7 - 1 / 250 - 1 / 8)
      hu0
    rw [← show (1 / 100 : ℝ) * u = (1 / 100 : ℝ) * d / n by dsimp only [u]; ring]; linarith
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ 0)
      (inv_nonneg.mpr hn_pos.le)
  · calc (n : ℝ)⁻¹ * ∑ i : Fin n, (max (score α q.1.1 q.2 (boolVec (q.1.2 i))) 0) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪q.2 - q.1.1, boolVec (q.1.2 i) - q.1.1⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rw [score_eq_inner_of_norm_le hB1]
            exact (pow_le_pow_left₀ (le_max_right _ _)
              (max_le (le_abs_self _) (abs_nonneg _)) 2).trans_eq (sq_abs _))
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ ‖q.2 - q.1.1‖ ^ 2 *
            ‖(empCov q.1.1 (fun i ↦ boolVec (q.1.2 i))).toEuclideanLin.toContinuousLinearMap‖ :=
          avg_inner_sq_le_norm_sq_mul_opNorm q.1.1 (fun i ↦ boolVec (q.1.2 i)) (q.2 - q.1.1)
      _ ≤ (α * √d) ^ 2 * (binaryCovConst * d / n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB1 2) hB4 (norm_nonneg _) (by positivity)
      _ = binaryCovConst * α ^ 2 * d ^ 2 / n := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

end BinaryGoodSet

end Papers.arxiv_2610_36458
