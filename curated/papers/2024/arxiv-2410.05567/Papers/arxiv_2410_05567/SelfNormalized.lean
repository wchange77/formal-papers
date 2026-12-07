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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2410_05567.LinearRegression

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Papers.arxiv_2410_05567.SubgaussianConcentration
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Concentration for Self-Normalized Errors and Quadratic Error Statistics

Non-asymptotic concentration bounds for $v = \varepsilon / \|\varepsilon\|_2$
($\varepsilon = \sigma V^{1/2} w$) and quadratic error statistics
(`ArxivVersionFinal.tex`, `arXiv:2410.05567v1`,
Lemmas A.1, A.2(a), S.12--S.14).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixSelfNorm {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Matrix Spectral, Quadratic-Form, and Orlicz Concentration Helpers -/

section Helpers

private lemma prob_dotProduct_w_sub_card_le {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    P.real {ω | w ω ⬝ᵥ w ω ≤ (1 - α) * (n : ℝ)} ≤
      Real.exp (-(α ^ 2 / (36 * (K_w ^ 2 + 2) ^ 2)) * (n : ℝ)) := by
  let X : Fin n → Ω → ℝ := fun k ω ↦ w ω k ^ 2 - 1; let K₁ : ℝ := K_w ^ 2 + 2
  have hK₁ : 0 < K₁ := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := (Real.le_log_iff_exp_le zero_lt_two).2
    (((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).1 (by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])).trans_eq (by norm_num))
  have hdiv2 : |(1 : ℝ)| / Real.log 2 ≤ 2 := by rw [abs_one, div_le_iff₀ (by linarith)]; linarith
  have hmk (k : Fin n) : Measurable (fun ω ↦ w ω k) := (measurable_pi_apply k).comp hw_meas
  have hmem2 (k : Fin n) : MemLp (fun ω ↦ w ω k) 2 P := memLp_two_of_variance_ne_zero
    (hmk k).aestronglyMeasurable (by rw [hw_var k]; exact one_ne_zero)
  have hmeanX (k : Fin n) : ∫ ω, X k ω ∂P = 0 := by
    have hv := variance_eq_sub (hmem2 k)
    rw [hw_var k, hw_mean k, zero_pow two_ne_zero, sub_zero] at hv; dsimp only [X]
    rw [integral_sub (hmem2 k).integrable_sq (integrable_const 1), integral_const, probReal_univ,
      show ∫ ω, w ω k ^ 2 ∂P = 1 by simpa [Pi.pow_apply] using hv.symm, one_smul, sub_self]
  have hnormX (k : Fin n) : eLuxemburgNorm (expPowerYoung 1) (X k) P ≤ ENNReal.ofReal K₁ :=
    (eLuxemburgNorm_expPowerYoung_one_sub_const_le ((hmk k).pow_const 2).aestronglyMeasurable
      1).trans <| (add_le_add ((eLuxemburgNorm_expPowerYoung_one_sq_le
        (hmk k).aestronglyMeasurable).trans (pow_le_pow_left' (hw_psi2 k) 2))
        (ENNReal.ofReal_le_ofReal hdiv2)).trans_eq
      (by rw [← ENNReal.ofReal_pow hKw.le, ← ENNReal.ofReal_add (sq_nonneg K_w) zero_le_two])
  have hindX : iIndepFun X P := hw_indep.comp (fun _ x ↦ x ^ 2 - 1) fun _ ↦ by fun_prop
  have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hev : {ω | w ω ⬝ᵥ w ω ≤ (1 - α) * (n : ℝ)} = {ω | ∑ k : Fin n, X k ω ≤ -(α * n)} := by
    ext ω; simp only [mem_ofPred_eq, X, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, dotProduct, sq]
    constructor <;> intro h <;> linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hαK : α ≤ K₁ := hα2.trans (by dsimp only [K₁]; linarith [sq_nonneg K_w])
  rw [hev]; refine (bernstein_orliczPsi1_sum_le_neg_le hs hindX
    (fun k _ ↦ (((hmk k).pow_const 2).sub measurable_const).aestronglyMeasurable)
    (fun k _ ↦ hmeanX k) (fun _ _ ↦ hK₁) (fun k _ ↦ hnormX k)
    (mul_nonneg hα0 (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sup'_const hs K₁, show ∑ _k : Fin n, K₁ ^ 2 = (n : ℝ) * K₁ ^ 2 by
      simp [Finset.sum_const, nsmul_eq_mul],
    show (α * n) ^ 2 / (n * K₁ ^ 2) = (α ^ 2 / K₁ ^ 2) * n by field_simp [hn_pos.ne', hK₁.ne'],
    min_eq_left (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hK₁) hK₁]
                    nlinarith [mul_le_mul_of_nonneg_left hαK (mul_nonneg hα0 hK₁.le)])]
  congr 1; dsimp only [K₁]; field_simp

private lemma minEigenvalue_le_one_of_trace {n : ℕ} [NeZero n] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (hV_tr : V.trace = (n : ℝ)) : hV.isHermitian.minEigenvalue ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hle : (n : ℝ) * hV.isHermitian.minEigenvalue ≤ n := calc
    (n : ℝ) * hV.isHermitian.minEigenvalue = ∑ _i : Fin n, hV.isHermitian.minEigenvalue := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, hV.isHermitian.eigenvalues i :=
      Finset.sum_le_sum fun i _ ↦ hV.isHermitian.minEigenvalue_le_eigenvalues i
    _ = n := by
      rw [← hV_tr]; simpa [Matrix.trace] using hV.isHermitian.trace_eq_sum_eigenvalues.symm
  nlinarith

private lemma sum_sq_cfcSqrt_row {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (i : Fin n) : ∑ k : Fin n, CFC.sqrt V i k ^ 2 = V i i := by
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i)
    (CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg)
  have hsym : (CFC.sqrt V)ᵀ = CFC.sqrt V :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hV.posDef_cfc_sqrt.isHermitian.eq
  rw [Matrix.mul_apply] at hmul; refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hmul
  rw [show CFC.sqrt V k i = CFC.sqrt V i k from congrArg (fun M ↦ M i k) hsym, sq]

private lemma sum_sq_entries_le_card_mul_maxEigenvalue {n : ℕ} [NeZero n]
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (hV_tr : V.trace = (n : ℝ)) :
    ∑ i : Fin n, ∑ j : Fin n, V i j ^ 2 ≤ (n : ℝ) * hV.isHermitian.maxEigenvalue := by
  have hV_sym : Vᵀ = V :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hV.isHermitian.eq
  have hfrob : ∑ i : Fin n, ∑ j : Fin n, V i j ^ 2 = (V * V).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show V j i = V i j from congrArg (fun M ↦ M i j) hV_sym, sq]
  have htr2 : (V * V).trace = ∑ j : Fin n, hV.isHermitian.eigenvalues j ^ 2 := by
    rw [← sq]; conv_lhs => rw [hV.isHermitian.spectral_theorem, ← map_pow]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]; simp
  rw [hfrob, htr2]
  have hle : ∑ j : Fin n, hV.isHermitian.eigenvalues j ^ 2 ≤
      ∑ j : Fin n, hV.isHermitian.maxEigenvalue * hV.isHermitian.eigenvalues j :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (hV.isHermitian.eigenvalues_le_maxEigenvalue j) (hV.posSemidef.eigenvalues_nonneg j)
  refine hle.trans_eq ?_
  rw [← Finset.mul_sum, show ∑ j : Fin n, hV.isHermitian.eigenvalues j = n from by
    rw [← hV_tr]; simpa [Matrix.trace] using hV.isHermitian.trace_eq_sum_eigenvalues.symm,
    mul_comm]

private lemma hansonWright_dotProduct_V_sub_card {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |w ω ⬝ᵥ (V *ᵥ w ω) - n|} ≤ 2 * Real.exp (-(1 / 131072 : ℝ) * min
      (t ^ 2 / (K_w ^ 4 * (n * hV.isHermitian.maxEigenvalue)))
      (t / (K_w ^ 2 * hV.isHermitian.maxEigenvalue))) := by
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rw [h0, Matrix.trace_zero] at hV_tr; linarith
  rw [show {ω | t ≤ |w ω ⬝ᵥ (V *ᵥ w ω) - n|} =
      {ω | t ≤ |quadForm V (fun i ω' ↦ w ω' i) ω - V.trace|} by
    ext ω; simp only [mem_ofPred_eq, hV_tr, quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    simp_rw [mul_assoc, mul_left_comm (w ω _)]]
  refine (hansonWright_orliczPsi2_unitVar hKw hw_indep
    (fun i ↦ ((measurable_pi_apply i).comp hw_meas).aestronglyMeasurable) hw_mean hw_var hw_psi2
    hV_ne ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hfrob := sum_sq_entries_le_card_mul_maxEigenvalue hV hV_tr
  have hlamMax_pos : 0 < hV.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hV.minEigenvalue_pos hV.isHermitian.minEigenvalue_le_maxEigenvalue
  have hfrob_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, V i j ^ 2 := by
    have h00 : 0 < V 0 0 := by simpa only [star_trivial, basisVec_dotProduct_matrix_mulVec_basisVec]
      using hV.dotProduct_mulVec_pos (basisVec_ne_zero (0 : Fin n))
    exact (sq_pos_iff.mpr h00.ne').trans_le
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin n))).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (0 : Fin n))))
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, hV.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact mul_le_mul_of_nonpos_left (min_le_min (div_le_div_of_nonneg_left (sq_nonneg t)
    (by positivity) (mul_le_mul_of_nonneg_left hfrob (by positivity))) le_rfl) (by norm_num)

private lemma abs_selfNormErrorVec_smul {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {σ : ℝ} (hσ : σ ≠ 0) {w : Fin n → ℝ} (hε : σ • (CFC.sqrt V *ᵥ w) ≠ 0) (i : Fin n) :
    (|selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w)) i| =
      |(CFC.sqrt V *ᵥ w) i| / Real.sqrt (w ⬝ᵥ (V *ᵥ w)) ∧ 0 < w ⬝ᵥ (V *ᵥ w)) := by
  set u := CFC.sqrt V *ᵥ w; have hw : w ≠ 0 := fun h0 ↦ hε (by simp [u, h0])
  have hnorm : ‖WithLp.toLp 2 (σ • u)‖ = ‖WithLp.toLp 2 (|σ| • u)‖ := by
    change ‖σ • WithLp.toLp 2 u‖ = ‖|σ| • WithLp.toLp 2 u‖; simp [norm_smul, abs_abs]
  rw [show |selfNormErrorVec (σ • u) i| = |selfNormErrorVec (|σ| • u) i| by
      simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul, abs_mul, hnorm, abs_abs],
    show u = CFC.sqrt V *ᵥ w from rfl, selfNormErrorVec_eq_selfNorm_w hV (abs_pos.mpr hσ) w]
  simp [Pi.smul_apply, smul_eq_mul, abs_mul, div_eq_inv_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    show 0 < w ⬝ᵥ (V *ᵥ w) by simpa only [star_trivial] using hV.dotProduct_mulVec_pos hw]

private lemma abs_selfNormErrorVec_le_one {n : ℕ} (ε : Fin n → ℝ) (i : Fin n) :
    (|selfNormErrorVec ε i| ≤ 1) := by
  by_cases hε : ε = 0; · subst hε; simp [selfNormErrorVec_def]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [← norm_selfNormErrorVec hε, EuclideanSpace.real_norm_sq_eq, sq_abs]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end Helpers

/-! ### 2. Coordinatewise Sub-Gaussian Concentration for Self-Normalized Errors (Lemma A.1) -/

section SelfNormTail

/-- Exponential tail constant $c(K_w, V_{\mathrm{lo}}, V_{\mathrm{up}}) > 0$ for Lemma A.1. -/
noncomputable def selfNormTailConst (K_w V_lo V_up : ℝ) : ℝ :=
  min (1 / (64 * (K_w ^ 2 + 2) ^ 2)) (V_lo / (192 * K_w ^ 2 * V_up))

/-- Definitional unfolding of `selfNormTailConst`. -/
lemma selfNormTailConst_def (K_w V_lo V_up : ℝ) : selfNormTailConst K_w V_lo V_up =
    min (1 / (64 * (K_w ^ 2 + 2) ^ 2)) (V_lo / (192 * K_w ^ 2 * V_up)) := rfl

/-- Positivity of `selfNormTailConst K_w V_lo V_up` for `K_w, V_lo, V_up > 0`. -/
lemma selfNormTailConst_pos {K_w V_lo V_up : ℝ} (hKw : 0 < K_w) (hVlo : 0 < V_lo)
    (hVup : 0 < V_up) : 0 < selfNormTailConst K_w V_lo V_up :=
  lt_min (by positivity) (by positivity)

/-- Non-asymptotic coordinatewise sub-Gaussian tail bound for the self-normalized error vector
$v = \varepsilon / \|\varepsilon\|_2$ with $\varepsilon = \sigma V^{1/2} w$ (Lemma A.1). -/
theorem prob_sqrt_card_abs_selfNormErrorVec_ge {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {σ V_lo V_up : ℝ} (hσ : σ ≠ 0) (hVlo : 0 < V_lo) (hVup : 0 < V_up) {i : Fin n}
    (hV_diag : V i i ≤ V_up / V_lo) (hε0 : P {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} = 0)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} ≤
      4 * Real.exp (-selfNormTailConst K_w V_lo V_up * hV.isHermitian.minEigenvalue * t ^ 2) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  rcases lt_or_ge (n : ℝ) (t ^ 2) with h_big | h_small
  · rw [show {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg n)
        (abs_selfNormErrorVec_le_one _ i)).trans_lt ((Real.sqrt_lt' ht).mpr h_big),
      measureReal_empty]; positivity
  set c := selfNormTailConst K_w V_lo V_up; set lamMin := hV.isHermitian.minEigenvalue
  have hlam_pos := hV.minEigenvalue_pos; have hlam_le := minEigenvalue_le_one_of_trace hV hV_tr
  have hsplit : {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} ⊆
      ({ω | w ω ⬝ᵥ w ω ≤ (1 - (3 / 4 : ℝ)) * n} ∪
        {ω | Real.sqrt lamMin * t / 2 ≤ |(CFC.sqrt V *ᵥ w ω) i|}) ∪
        {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} := by
    intro ω hω; simp only [mem_union, mem_ofPred_eq] at hω ⊢
    by_cases h0 : σ • (CFC.sqrt V *ᵥ w ω) = 0; · exact Or.inr h0
    refine Or.inl ?_; by_cases hw : w ω ⬝ᵥ w ω ≤ (1 - (3 / 4 : ℝ)) * n; · exact Or.inl hw
    refine Or.inr ?_; obtain ⟨hv_eq, hq_pos⟩ := abs_selfNormErrorVec_smul hV hσ h0 i
    rw [hv_eq, mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr hq_pos)] at hω
    have h2 : Real.sqrt n / 2 ≤ Real.sqrt (w ω ⬝ᵥ w ω) :=
      Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith)
    have h3 : Real.sqrt lamMin * Real.sqrt (w ω ⬝ᵥ w ω) ≤ Real.sqrt (w ω ⬝ᵥ (V *ᵥ w ω)) :=
      (Real.sqrt_mul hlam_pos.le _).symm ▸
        Real.sqrt_le_sqrt (hV.isHermitian.minEigenvalue_mul_dotProduct_le (w ω))
    exact le_of_mul_le_mul_left (by linarith [(mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans h3) ht.le).trans hω])
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))
  have hm1 : P.real {ω | w ω ⬝ᵥ w ω ≤ (1 - (3 / 4 : ℝ)) * n} ≤
      Real.exp (-c * lamMin * t ^ 2) := by
    refine (prob_dotProduct_w_sub_card_le hn1 hw_meas hw_indep hw_mean hw_var hKw hw_psi2
      (by norm_num) (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
    have hc1 : c ≤ 1 / (64 * (K_w ^ 2 + 2) ^ 2) := min_le_left _ _
    have hlt : c * (lamMin * t ^ 2) ≤ (1 / (64 * (K_w ^ 2 + 2) ^ 2)) * (1 * (n : ℝ)) := by
      have := (selfNormTailConst_pos hKw hVlo hVup).le; gcongr
    rw [show (3 / 4 : ℝ) ^ 2 / (36 * (K_w ^ 2 + 2) ^ 2) = 1 / (64 * (K_w ^ 2 + 2) ^ 2) by
      field_simp; ring]; linarith
  have hm2 : P.real {ω | Real.sqrt lamMin * t / 2 ≤ |(CFC.sqrt V *ᵥ w ω) i|} ≤
      2 * Real.exp (-c * lamMin * t ^ 2) := by
    let S := CFC.sqrt V; let K₂ : ℝ := Real.sqrt (48 * K_w ^ 2 * (V_up / V_lo))
    have hK₂_pos : 0 < K₂ := Real.sqrt_pos.mpr (by positivity)
    have hmk (k : Fin n) : Measurable (fun ω ↦ w ω k) := (measurable_pi_apply k).comp hw_meas
    have hS_m : AEStronglyMeasurable (fun ω ↦ (S *ᵥ w ω) i) P := (Finset.measurable_sum
      Finset.univ fun k _ ↦ measurable_const.mul (hmk k)).aestronglyMeasurable
    have hindS : iIndepFun (fun k ω ↦ S i k * w ω k) P :=
      hw_indep.comp (fun k x ↦ S i k * x) fun _ ↦ by fun_prop
    have hS_norm : eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ (S *ᵥ w ω) i) P ≤
        ENNReal.ofReal K₂ := by
      rw [show (fun ω ↦ (S *ᵥ w ω) i) = fun ω ↦ ∑ k : Fin n, S i k * w ω k by
        ext ω; simp [Matrix.mulVec, dotProduct]]
      refine (eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun (K := fun k ↦ |S i k| * K_w)
        hindS (fun k _ ↦ (measurable_const.mul (hmk k)).aestronglyMeasurable)
        (fun k _ ↦ by rw [integral_const_mul, hw_mean k, mul_zero]) (fun k _ ↦ by positivity)
        fun k _ ↦ ?_).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      · rw [show (fun ω ↦ S i k * w ω k) = S i k • fun ω ↦ w ω k from rfl,
          eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero two_pos)
            (S i k) (fun ω ↦ w ω k) P, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hw_psi2 k) zero_le
      · rw [show ∑ k : Fin n, (|S i k| * K_w) ^ 2 = K_w ^ 2 * V i i by
            simp_rw [mul_pow, sq_abs, ← Finset.sum_mul]; dsimp only [S]
            rw [sum_sq_cfcSqrt_row hV i]; ring,
          show 48 * (K_w ^ 2 * V i i) = 48 * K_w ^ 2 * V i i by ring]; gcongr
    refine (measureReal_abs_ge_le_of_eLuxemburgNorm_expPowerYoung one_le_two hK₂_pos
      (by positivity : 0 ≤ Real.sqrt lamMin * t / 2) hS_m hS_norm).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hc2 : c ≤ V_lo / (192 * K_w ^ 2 * V_up) := min_le_right _ _
    have hcmp : c * lamMin * t ^ 2 ≤ V_lo / (192 * K_w ^ 2 * V_up) * lamMin * t ^ 2 := by gcongr
    rw [Real.rpow_two, div_pow, div_pow, mul_pow, Real.sq_sqrt hlam_pos.le,
      Real.sq_sqrt (by positivity : 0 ≤ 48 * K_w ^ 2 * (V_up / V_lo))]
    linarith [show lamMin * t ^ 2 / 2 ^ 2 / (48 * K_w ^ 2 * (V_up / V_lo)) =
      V_lo / (192 * K_w ^ 2 * V_up) * lamMin * t ^ 2 by
      field_simp [hKw.ne', hVlo.ne', hVup.ne']; ring]
  have hP0 : P.real {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} = 0 := by rw [Measure.real, hε0]; simp
  linarith [(measureReal_mono hsplit (measure_ne_top P _)).trans (measureReal_union_le _ _),
    measureReal_union_le (μ := P) {ω | w ω ⬝ᵥ w ω ≤ (1 - (3 / 4 : ℝ)) * n}
      {ω | Real.sqrt lamMin * t / 2 ≤ |(CFC.sqrt V *ᵥ w ω) i|},
    (Real.exp_pos (-c * lamMin * t ^ 2)).le]

/-- Specialization of `prob_sqrt_card_abs_selfNormErrorVec_ge` under `RegularityConditions`. -/
theorem RegularityConditions.prob_sqrt_card_abs_selfNormErrorVec_ge {n₀ : ℕ} {d : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ} {σ : ℕ → ℝ}
    {K_w K_z V_lo V_up : ℝ} (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    (P n).real {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) i|} ≤
      4 * Real.exp (-selfNormTailConst K_w V_lo V_up *
        (h.V_posDef n hn).isHermitian.minEigenvalue * t ^ 2) :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_sqrt_card_abs_selfNormErrorVec_ge (h.V_posDef n hn)
    (h.V_trace n hn) (h.w_meas n hn) (h.w_indep n hn) (h.w_mean n hn) (h.w_var n hn) h.K_w_pos
    (h.w_psi2 n hn) (h.σ_pos n hn).ne' h.V_lo_pos h.V_up_pos (h.diag_V_le hn i)
    (h.ae_eps_ne_zero hn) ht

end SelfNormTail

/-! ### 3. Lower and Upper Concentration Events for $w$ (Lemmas S.12--S.14) -/

section WConcentrationEvents

/-- Exponential tail constant $\widetilde{c}_4(K_w) > 0$ for $\{w^\top w \le n / 2\}$. -/
noncomputable def wConstE1 (K_w : ℝ) : ℝ := 1 / (144 * (K_w ^ 2 + 2) ^ 2)

/-- Definitional unfolding of `wConstE1`. -/
lemma wConstE1_def (K_w : ℝ) : wConstE1 K_w = 1 / (144 * (K_w ^ 2 + 2) ^ 2) := rfl

/-- Positivity of `wConstE1 K_w`. -/
lemma wConstE1_pos (K_w : ℝ) : 0 < wConstE1 K_w := by rw [wConstE1_def]; positivity

/-- Lower-tail bound $\mathbb{P}(w^\top w \le n / 2) \le \exp(-\widetilde{c}_4 n)$
(Lemma S.12). -/
theorem prob_dotProduct_w_le_half_card {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w) :
    P.real {ω | w ω ⬝ᵥ w ω ≤ (n : ℝ) / 2} ≤ Real.exp (-wConstE1 K_w * (n : ℝ)) := by
  rw [show {ω | w ω ⬝ᵥ w ω ≤ (n : ℝ) / 2} = {ω | w ω ⬝ᵥ w ω ≤ (1 - (1 / 2 : ℝ)) * n} by
    ext ω; simp only [mem_ofPred_eq]; ring_nf]
  refine (prob_dotProduct_w_sub_card_le hn hw_meas hw_indep hw_mean hw_var hKw hw_psi2
    (by norm_num) (by norm_num)).trans_eq (by rw [wConstE1_def]; congr 1; field_simp; ring)

/-- Upper-tail concentration $\mathbb{P}(w^\top V w - n \ge \gamma^2 n) \le 2 / \sqrt{n}$
with $\gamma = \sqrt{c_5 \log n}$ (Lemma S.13). -/
theorem prob_dotProduct_V_sub_card_ge {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    (c₅_min : ℝ)
    (hn_exp : Real.exp (1 / max c₅_min (65536 * max (K_w ^ 4) (K_w ^ 2))) < (n : ℝ)) :
    let c₅ := max c₅_min (65536 * max (K_w ^ 4) (K_w ^ 2)); let γ := Real.sqrt (c₅ * Real.log n)
    P.real {ω | γ ^ 2 * n ≤ w ω ⬝ᵥ (V *ᵥ w ω) - n} ≤ 2 / Real.sqrt n := by
  dsimp only; have : NeZero n := ⟨by omega⟩
  set c₅ := max c₅_min (65536 * max (K_w ^ 4) (K_w ^ 2)); set γ := Real.sqrt (c₅ * Real.log n)
  have hc₅_pos : 0 < c₅ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_gt : 1 / c₅ < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_exp
  have hγ_sq_gt : 1 < c₅ * Real.log n := (div_lt_iff₀' hc₅_pos).mp hlog_gt
  have hγ_sq : γ ^ 2 = c₅ * Real.log n := Real.sq_sqrt (by linarith)
  refine ((measureReal_mono (show {ω | γ ^ 2 * n ≤ w ω ⬝ᵥ (V *ᵥ w ω) - n} ⊆
      {ω | γ ^ 2 * n ≤ |w ω ⬝ᵥ (V *ᵥ w ω) - n|} from
    fun _ hω ↦ (mem_ofPred_eq.mp hω).trans (le_abs_self _)) (measure_ne_top P _)).trans
    (hansonWright_dotProduct_V_sub_card hV hV_tr hw_meas hw_indep hw_mean hw_var hKw hw_psi2
      (mul_nonneg (sq_nonneg γ) hn_pos.le))).trans ?_
  set lamMax := hV.isHermitian.maxEigenvalue
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hV.minEigenvalue_pos hV.isHermitian.minEigenvalue_le_maxEigenvalue
  have hlamMax_le : lamMax ≤ n := by simpa only [lamMax, hV_tr, hV.isHermitian.maxEigenvalue_def]
    using hV.posSemidef.eigenvalues₀_zero_le_trace
  have hc₅_ge := le_max_right c₅_min (65536 * max (K_w ^ 4) (K_w ^ 2))
  have hK4 : 131072 * K_w ^ 4 ≤ 2 * c₅ := by linarith [hc₅_ge, le_max_left (K_w ^ 4) (K_w ^ 2)]
  have hK2 : 131072 * K_w ^ 2 ≤ 2 * c₅ := by linarith [hc₅_ge, le_max_right (K_w ^ 4) (K_w ^ 2)]
  have hstep : (1 / 2 : ℝ) * Real.log n ≤ n * γ ^ 2 / (2 * c₅ * lamMax) := by
    rw [hγ_sq, le_div_iff₀ (by positivity)]
    nlinarith [hlamMax_le, mul_nonneg hc₅_pos.le ((div_pos one_pos hc₅_pos).trans hlog_gt).le]
  have hmin_ge : (1 / 2 : ℝ) * Real.log n ≤ (1 / 131072 : ℝ) * min
      ((γ ^ 2 * n) ^ 2 / (K_w ^ 4 * (n * lamMax))) (γ ^ 2 * n / (K_w ^ 2 * lamMax)) := by
    refine hstep.trans ?_; rw [mul_min_of_nonneg _ _ (by norm_num)]; refine le_min ?_ ?_
    · have hpow : γ ^ 2 ≤ γ ^ 4 := by nlinarith [sq_nonneg γ]
      have hnum : (n : ℝ) ^ 2 * γ ^ 2 ≤ (γ ^ 2 * n) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      rw [show (n : ℝ) * γ ^ 2 / (2 * c₅ * lamMax) = (n : ℝ) ^ 2 * γ ^ 2 / (2 * c₅ * (n * lamMax))
        by field_simp [hn_pos.ne', hc₅_pos.ne', hlamMax_pos.ne']]
      exact (div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul_of_nonneg_right hK4 (by positivity))).trans_eq (by ring)
    · exact (by rw [mul_comm (n : ℝ) (γ ^ 2)]; gcongr : (n : ℝ) * γ ^ 2 / (2 * c₅ * lamMax) ≤
        γ ^ 2 * n / (131072 * K_w ^ 2 * lamMax)).trans_eq (by ring)
  have hexp_eq : 2 * Real.exp (-((1 / 2 : ℝ) * Real.log n)) = 2 / Real.sqrt n := by
    rw [show -((1 / 2 : ℝ) * Real.log n) = Real.log n * (-(1 / 2 : ℝ)) by ring,
      ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two).trans_eq hexp_eq

/-- Uniform $L^\infty$ bound for $v = \varepsilon / \|\varepsilon\|_2$
(Lemma S.14). -/
theorem prob_exists_abs_selfNormErrorVec_gt {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {σ V_lo V_up : ℝ} (hσ : σ ≠ 0) (hVlo : 0 < V_lo) (hVup : 0 < V_up)
    (hV_diag : ∀ i : Fin n, V i i ≤ V_up / V_lo)
    (hε0 : P {ω | σ • (CFC.sqrt V *ᵥ w ω) = 0} = 0) :
    let c := selfNormTailConst K_w V_lo V_up
    P.real {ω | ∃ i : Fin n, Real.sqrt (3 / (2 * c * hV.isHermitian.minEigenvalue)) *
        Real.sqrt (Real.log n / n) < |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} ≤
      4 / Real.sqrt n := by
  dsimp only; set c := selfNormTailConst K_w V_lo V_up; set lamMin := hV.isHermitian.minEigenvalue
  have hn1 : 1 ≤ n := NeZero.one_le
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans
      (by rw [probReal_univ]; norm_num)
  have hc_pos := selfNormTailConst_pos hKw hVlo hVup; have hlam_pos := hV.minEigenvalue_pos
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set t := Real.sqrt (3 / (2 * c * lamMin) * Real.log n)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hsub : {ω | ∃ i : Fin n, Real.sqrt (3 / (2 * c * lamMin)) *
      Real.sqrt (Real.log n / n) < |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {ω | t ≤ Real.sqrt n * |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w ω)) i|} := by
    rintro ω ⟨i, hi⟩; refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    have hmul : Real.sqrt n * (Real.sqrt (3 / (2 * c * lamMin)) * Real.sqrt (Real.log n / n)) =
        t := by rw [mul_left_comm, ← Real.sqrt_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne',
          ← Real.sqrt_mul (by positivity)]
    exact hmul ▸ (mul_lt_mul_of_pos_left hi (Real.sqrt_pos.mpr hn_pos)).le
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le Finset.univ _)).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 4 * Real.exp (-(3 / 2 : ℝ) * Real.log n))
      fun i _ ↦ ?_).trans_eq ?_)
  · refine (prob_sqrt_card_abs_selfNormErrorVec_ge hV hV_tr hw_meas hw_indep hw_mean hw_var
      hKw hw_psi2 hσ hVlo hVup (hV_diag i) hε0 ht_pos).trans_eq ?_
    rw [Real.sq_sqrt (by positivity)]; congr 2
    have hmul_eq : c * lamMin * (3 / (2 * c * lamMin) * Real.log n) =
        (3 / 2 : ℝ) * Real.log n := by
      have hne : c * lamMin ≠ 0 := (mul_pos hc_pos hlam_pos).ne'
      calc
        c * lamMin * (3 / (2 * c * lamMin) * Real.log n)
            = (c * lamMin) / (2 * (c * lamMin)) * 3 * Real.log n := by ring
        _ = 2⁻¹ * 3 * Real.log n := by rw [div_mul_cancel_right₀ hne]
        _ = (3 / 2 : ℝ) * Real.log n := by ring
    rw [show -c * lamMin * (3 / (2 * c * lamMin) * Real.log n) =
        -(c * lamMin * (3 / (2 * c * lamMin) * Real.log n)) by ring, hmul_eq]
    ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show -(3 / 2 : ℝ) * Real.log n = Real.log n * (-(3 / 2 : ℝ)) by ring,
      ← Real.rpow_def_of_pos hn_pos, show (n : ℝ) * (4 * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
        4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hn_pos, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Specialization of `prob_exists_abs_selfNormErrorVec_gt` under `RegularityConditions`. -/
theorem RegularityConditions.prob_exists_abs_selfNormErrorVec_gt {n₀ : ℕ} {d : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ} {σ : ℕ → ℝ}
    {K_w K_z V_lo V_up : ℝ} (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) :
    let c := selfNormTailConst K_w V_lo V_up
    (P n).real {ω | ∃ i : Fin n, Real.sqrt (3 / (2 * c *
        (h.V_posDef n hn).isHermitian.minEigenvalue)) * Real.sqrt (Real.log n / n) <
        |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) i|} ≤ 4 / Real.sqrt n :=
  have : IsProbabilityMeasure (P n) := h.prob n hn
  Papers.arxiv_2410_05567.prob_exists_abs_selfNormErrorVec_gt (h.V_posDef n hn)
    (h.V_trace n hn) (h.w_meas n hn) (h.w_indep n hn) (h.w_mean n hn) (h.w_var n hn) h.K_w_pos
    (h.w_psi2 n hn) (h.σ_pos n hn).ne' h.V_lo_pos h.V_up_pos (fun i ↦ h.diag_V_le hn i)
    (h.ae_eps_ne_zero hn)

end WConcentrationEvents

/-! ### 4. Stability of $\delta = w^\top V w / n$ (Lemma A.2(a)) -/

section ErrorQuadStatConvergence

/-- Non-asymptotic Hanson--Wright concentration bound for $\delta - 1 = w^\top V w / n - 1$. -/
theorem prob_abs_errorQuadStat_sub_one_ge_max_sq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    (hV_tr : V.trace = (n : ℝ)) {w : Ω → Fin n → ℝ} (hw_meas : Measurable w)
    (hw_indep : iIndepFun (fun i ω ↦ w ω i) P) (hw_mean : ∀ i : Fin n, ∫ ω, w ω i ∂P = 0)
    (hw_var : ∀ i : Fin n, Var[fun ω ↦ w ω i; P] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ i, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w ω i) P ≤ ENNReal.ofReal K_w)
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | max r (r ^ 2) ≤ |errorQuadStat V (w ω) - 1|} ≤
      2 * Real.exp (-(1 / (131072 * max (K_w ^ 4) (K_w ^ 2))) *
        (n : ℝ) * r ^ 2 / hV.isHermitian.maxEigenvalue) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); set m := max r (r ^ 2)
  rw [show {ω | m ≤ |errorQuadStat V (w ω) - 1|} = {ω | m * n ≤ |w ω ⬝ᵥ (V *ᵥ w ω) - n|} by
    ext ω; simp only [mem_ofPred_eq, errorQuadStat_def, show (w ω ⬝ᵥ (V *ᵥ w ω)) / n - 1 =
      (w ω ⬝ᵥ (V *ᵥ w ω) - n) / n by field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos,
      le_div_iff₀ hn_pos]]
  refine (hansonWright_dotProduct_V_sub_card hV hV_tr hw_meas hw_indep hw_mean hw_var hKw hw_psi2
    (mul_nonneg (le_max_of_le_left hr) hn_pos.le)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  set lamMax := hV.isHermitian.maxEigenvalue
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hV.minEigenvalue_pos hV.isHermitian.minEigenvalue_le_maxEigenvalue
  have hK4_le := le_max_left (K_w ^ 4) (K_w ^ 2); have hK2_le := le_max_right (K_w ^ 4) (K_w ^ 2)
  have hr2_m := le_max_right r (r ^ 2)
  have hr2_m2 : r ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hr (le_max_left _ _) 2
  have h1 : (n : ℝ) * r ^ 2 / (max (K_w ^ 4) (K_w ^ 2) * lamMax) ≤
      (m * n) ^ 2 / (K_w ^ 4 * (n * lamMax)) := by
    rw [show (n : ℝ) * r ^ 2 / (max (K_w ^ 4) (K_w ^ 2) * lamMax) =
      (n : ℝ) ^ 2 * r ^ 2 / (max (K_w ^ 4) (K_w ^ 2) * (n * lamMax)) by
      field_simp [hn_pos.ne', hlamMax_pos.ne']]
    exact (by gcongr : _ ≤ (n : ℝ) ^ 2 * m ^ 2 / (K_w ^ 4 * (n * lamMax))).trans_eq (by ring)
  have h2 : (n : ℝ) * r ^ 2 / (max (K_w ^ 4) (K_w ^ 2) * lamMax) ≤ m * n / (K_w ^ 2 * lamMax) :=
    (by gcongr : _ ≤ (n : ℝ) * m / (K_w ^ 2 * lamMax)).trans_eq (by ring)
  exact (mul_le_mul_of_nonpos_left (le_min h1 h2) (by norm_num : -(1 / 131072 : ℝ) ≤ 0)).trans_eq
    (by ring)

/-- Convergence in probability $\delta_n \to 1$ when $\lambda_{\max}(V_n) \le C n^\iota$,
$\iota < 1$ (Lemma A.2(a)). -/
theorem tendstoInProb_errorQuadStat_one (n₀ : ℕ) (hn₀ : 1 ≤ n₀) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (hprob : ∀ n, n₀ ≤ n → IsProbabilityMeasure (P n)) (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (hV_pos : ∀ n, n₀ ≤ n → (V n).PosDef) (hV_tr : ∀ n, n₀ ≤ n → (V n).trace = (n : ℝ))
    (w : ∀ n, Ω n → Fin n → ℝ) (hw_meas : ∀ n, n₀ ≤ n → Measurable (w n))
    (hw_indep : ∀ n, n₀ ≤ n → iIndepFun (fun i ω ↦ w n ω i) (P n))
    (hw_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∫ ω, w n ω i ∂(P n) = 0)
    (hw_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, Var[fun ω ↦ w n ω i; P n] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ n, n₀ ≤ n → ∀ i,
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w n ω i) (P n) ≤ ENNReal.ofReal K_w)
    {ι C : ℝ} (hι : ι < 1) (hC : 0 < C) (hV_max : ∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n),
      (hV_pos n hn).isHermitian.maxEigenvalue ≤ C * (n : ℝ) ^ ι) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |errorQuadStat (V n) (w n ω) - 1|})
      atTop (𝓝 0) := by
  intro ε hε; let r : ℝ := min ε (Real.sqrt ε)
  have hr_pos : 0 < r := lt_min hε (Real.sqrt_pos.mpr hε)
  have hmax_le : max r (r ^ 2) ≤ ε := max_le (min_le_left _ _)
    ((pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hε.le))
  let c₀ : ℝ := r ^ 2 / (131072 * max (K_w ^ 4) (K_w ^ 2) * C)
  have hc₀_pos : 0 < c₀ := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | ε ≤ |errorQuadStat (V n) (w n ω) - 1|} ≤
        2 * Real.exp (-c₀ * (n : ℝ) ^ (1 - ι)) := by
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have : NeZero n := ⟨by omega⟩; have : IsProbabilityMeasure (P n) := hprob n hn
    refine ((measureReal_mono (show {ω | ε ≤ |errorQuadStat (V n) (w n ω) - 1|} ⊆
        {ω | max r (r ^ 2) ≤ |errorQuadStat (V n) (w n ω) - 1|} from
        fun _ hω ↦ hmax_le.trans (mem_ofPred_eq.mp hω)) (measure_ne_top (P n) _)).trans
      (prob_abs_errorQuadStat_sub_one_ge_max_sq (hV_pos n hn) (hV_tr n hn) (hw_meas n hn)
        (hw_indep n hn) (hw_mean n hn) (hw_var n hn) hKw (hw_psi2 n hn) hr_pos.le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlam_pos : 0 < (hV_pos n hn).isHermitian.maxEigenvalue :=
      lt_of_lt_of_le (hV_pos n hn).minEigenvalue_pos
        (hV_pos n hn).isHermitian.minEigenvalue_le_maxEigenvalue
    have hdiv : c₀ * (n : ℝ) ^ (1 - ι) ≤ (1 / (131072 * max (K_w ^ 4) (K_w ^ 2))) * (n : ℝ) *
        r ^ 2 / (hV_pos n hn).isHermitian.maxEigenvalue := by
      rw [Real.rpow_sub hn_pos 1 ι, Real.rpow_one, show c₀ * ((n : ℝ) / (n : ℝ) ^ ι) =
        (1 / (131072 * max (K_w ^ 4) (K_w ^ 2))) * n * r ^ 2 / (C * n ^ ι) by dsimp [c₀]; ring]
      gcongr; exact hV_max n hn
    simpa only [neg_mul, neg_div] using neg_le_neg hdiv
  have hlim_exp : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c₀ * (n : ℝ) ^ (1 - ι))) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc₀_pos
        ((tendsto_rpow_atTop (sub_pos.mpr hι)).comp tendsto_natCast_atTop_atTop)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Asymptotic $\Theta(n^\iota)$ formulation ($\lambda_{\max}(V_n) \asymp n^\iota$, $\iota < 1$)
of convergence in probability $\delta_n \to 1$ (Lemma A.2(a)). -/
theorem tendstoInProb_errorQuadStat_one_of_isTheta (n₀ : ℕ) (hn₀ : 1 ≤ n₀) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (hprob : ∀ n, n₀ ≤ n → IsProbabilityMeasure (P n)) (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (hV_pos : ∀ n, n₀ ≤ n → (V n).PosDef) (hV_tr : ∀ n, n₀ ≤ n → (V n).trace = (n : ℝ))
    (w : ∀ n, Ω n → Fin n → ℝ) (hw_meas : ∀ n, n₀ ≤ n → Measurable (w n))
    (hw_indep : ∀ n, n₀ ≤ n → iIndepFun (fun i ω ↦ w n ω i) (P n))
    (hw_mean : ∀ n, n₀ ≤ n → ∀ i : Fin n, ∫ ω, w n ω i ∂(P n) = 0)
    (hw_var : ∀ n, n₀ ≤ n → ∀ i : Fin n, Var[fun ω ↦ w n ω i; P n] = 1) {K_w : ℝ} (hKw : 0 < K_w)
    (hw_psi2 : ∀ n, n₀ ≤ n → ∀ i,
      eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ w n ω i) (P n) ≤ ENNReal.ofReal K_w)
    {ι : ℝ} (hι : ι < 1) (lamMax : ℕ → ℝ) (hlam_eq : ∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n),
      (hV_pos n hn).isHermitian.maxEigenvalue = lamMax n)
    (hlam_theta : lamMax =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ ι) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |errorQuadStat (V n) (w n ω) - 1|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC_ev⟩ := hlam_theta.isBigO.bound; obtain ⟨N, hN⟩ := eventually_atTop.mp hC_ev
  refine tendstoInProb_errorQuadStat_one (max n₀ (max N 1)) (by omega) P
    (fun n hn ↦ hprob n (by omega)) V (fun n hn ↦ hV_pos n (by omega))
    (fun n hn ↦ hV_tr n (by omega)) w (fun n hn ↦ hw_meas n (by omega))
    (fun n hn ↦ hw_indep n (by omega)) (fun n hn ↦ hw_mean n (by omega))
    (fun n hn ↦ hw_var n (by omega)) hKw (fun n hn ↦ hw_psi2 n (by omega))
    hι (lt_max_of_lt_right zero_lt_one) (C := max C 1) fun n _ hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hO := hN n (by omega)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le ι)] at hO
  exact ((hlam_eq n (by omega)).trans_le (le_abs_self _)).trans
    (hO.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hn_pos.le ι)))

end ErrorQuadStatConvergence

end Papers.arxiv_2410_05567
