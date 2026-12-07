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

public import Papers.arxiv_2410_05567.BlockExchangeableConcentration
public import Papers.arxiv_2410_05567.LinearRegression

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2410_05567.Power
import Papers.arxiv_2410_05567.PowerTools
import Papers.arxiv_2410_05567.RegressionDecomposition
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Block-Diagonal and Exchangeable Power Approximation (Corollaries S.1 and 3.1)

Formalizes the eigenvalue lower bound for block-diagonal exchangeable correlation matrices, the
$\log n / \sqrt{n}$ local-power approximation bound `localPower_blockDiag_sub_le`,
**Corollary S.1** (`blockDiag_exchangeable_power_approx`), and **Corollary 3.1**
(`exchangeable_power_approx`) from `ArxivVersionFinal.tex`
(`arXiv:2410.05567v1`, Section 3 and Supplementary Materials Section C.3).

## Main declarations

- `blockDiagCorrMatrix_isHermitian`, `posDef_blockDiagCorrMatrix_reindex`,
  `minEigenvalue_blockDiag_ge`: Hermitian structure, positive definiteness, and spectral lower
  bound $\lambda_{\min}(V) \ge c_{\min}$ for block-diagonal exchangeable matrices.
- `localPower_blockDiag_sub_le`: non-asymptotic coupling bound comparing $\pi(h, V)$ and
  $\pi(h, \rho_1, \dots, \rho_K, r_1, \dots, r_K)$ using Lemmas S.15--S.17.
- `blockDiag_exchangeable_power_approx`: **Corollary S.1**.
- `exchangeable_power_approx`: **Corollary 3.1**,
  obtained at $K = 1$.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixBEP {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Eigenvalue Bound and $K = 1$ Specializations -/

section BlockSpectral

lemma blockDiagCorrMatrix_isSymm {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ) :
    (blockDiagCorrMatrix blk ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiagCorrMatrix_def, Matrix.of_apply]
  by_cases hp : (finSigmaFinEquiv.symm j).1 = (finSigmaFinEquiv.symm i).1
  · by_cases hij : j = i
    · subst hij; simp
    · simp only [hp, ↓reduceIte, hij, Ne.symm hij]
  · simp only [hp, Ne.symm hp, ↓reduceIte]

lemma blockDiagCorrMatrix_isHermitian {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ) :
    (blockDiagCorrMatrix blk ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact blockDiagCorrMatrix_isSymm blk ρ

lemma isHermitian_blockDiagCorrMatrix_reindex {K n : ℕ} (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) (ρ : Fin K → ℝ) :
    ((blockDiagCorrMatrix blk ρ).reindex (finCongr hblk_sum) (finCongr hblk_sum)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun (blockDiagCorrMatrix_isSymm blk ρ) _) _

private lemma dotProduct_comp_equiv_self {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℝ) :
    (x ∘ e) ⬝ᵥ (x ∘ e) = x ⬝ᵥ x := by
  simp only [dotProduct]
  exact Fintype.sum_equiv e (fun i ↦ x (e i) * x (e i)) (fun j ↦ x j * x j) fun _ ↦ rfl

private lemma dotProduct_blockDiagCorrMatrix_ge {K n : ℕ} (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) {c_min : ℝ} (ρ : Fin K → ℝ)
    (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min)) (x : Fin n → ℝ) :
    c_min * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (((blockDiagCorrMatrix blk ρ).reindex
        (finCongr hblk_sum) (finCongr hblk_sum)) *ᵥ x) := by
  let e := finCongr hblk_sum
  rw [dotProduct_reindex_mulVec e (blockDiagCorrMatrix blk ρ) x,
    dotProduct_blockDiagCorrMatrix_mulVec blk ρ (x ∘ e),
    dotProduct_blockDiagResidualMatrix_mulVec blk ρ (x ∘ e)]
  have h1_nonneg : 0 ≤ ∑ k : Fin K, (blk k : ℝ) * ρ k * blockSubMeanZ blk (x ∘ e) k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hρ k).1) (sq_nonneg _)
  have h2_ge : c_min * ((x ∘ e) ⬝ᵥ (x ∘ e)) ≤
      ∑ k : Fin K, (1 - ρ k) * blockSubSumSq blk (x ∘ e) k := by
    rw [← sum_blockSubSumSq_eq_dotProduct blk (x ∘ e), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq_nn : 0 ≤ blockSubSumSq blk (x ∘ e) k := by
      rw [blockSubSumSq_def]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith [(hρ k).2]) hsq_nn
  rw [dotProduct_comp_equiv_self e x] at h2_ge
  linarith

lemma posDef_blockDiagCorrMatrix_reindex {K n : ℕ} (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) {c_min : ℝ} (hc_pos : 0 < c_min) (ρ : Fin K → ℝ)
    (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min)) :
    ((blockDiagCorrMatrix blk ρ).reindex (finCongr hblk_sum) (finCongr hblk_sum)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagCorrMatrix_reindex blk hblk_sum ρ) fun x hx ↦ ?_
  simp only [star_trivial]
  have hdot_pos : 0 < x ⬝ᵥ x := by
    rcases Function.ne_iff.mp hx with ⟨i, hi⟩
    refine lt_of_lt_of_le (sq_pos_iff.mpr hi) ?_
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_pos hc_pos hdot_pos)
    (dotProduct_blockDiagCorrMatrix_ge blk hblk_sum ρ hρ x)

/-- For a block-diagonal exchangeable correlation matrix with $\rho_k \in [0, 1 - c_{\min}]$,
$\lambda_{\min}(V) \ge c_{\min}$. -/
theorem minEigenvalue_blockDiag_ge {K n : ℕ} [NeZero n] (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) {c_min : ℝ} (ρ : Fin K → ℝ)
    (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min)) :
    c_min ≤ (isHermitian_blockDiagCorrMatrix_reindex blk hblk_sum ρ).minEigenvalue :=
  minEigenvalue_ge_of_forall_dotProduct (isHermitian_blockDiagCorrMatrix_reindex blk hblk_sum ρ)
    fun x ↦ dotProduct_blockDiagCorrMatrix_ge blk hblk_sum ρ hρ x

private lemma blockDiagCorrMatrix_one_eq_exchangeable (n : ℕ) (ρ₀ : ℝ) :
    (blockDiagCorrMatrix (fun _ : Fin 1 ↦ n) (fun _ ↦ ρ₀)).reindex
        (finCongr (by simp)) (finCongr (by simp)) =
      exchangeableCorrMatrix n ρ₀ := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDiagCorrMatrix_def,
    Matrix.of_apply, exchangeableCorrMatrix_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hpq :
      (finSigmaFinEquiv.symm ((finCongr (by simp : ∑ _ : Fin 1, n = n)).symm i)).1 =
      (finSigmaFinEquiv.symm ((finCongr (by simp : ∑ _ : Fin 1, n = n)).symm j)).1 :=
    Subsingleton.elim _ _
  simp only [hpq, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> ring

private lemma measurable_stdNormalCdf_div_sqrt {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) (h_alt zα : ℝ) :
    Measurable (fun x : α ↦ stdNormalCdf (h_alt / Real.sqrt (g x) - zα)) :=
  continuous_stdNormalCdf.measurable.comp
    ((measurable_const.div (continuous_sqrt.measurable.comp hg)).sub measurable_const)

private lemma blockExchangeableLocalPower_one_eq_exchangeable (h zα ρ₀ : ℝ) :
    blockExchangeableLocalPower h zα (fun _ : Fin 1 ↦ ρ₀) (fun _ ↦ 1) =
      exchangeableLocalPower h zα ρ₀ := by
  rw [blockExchangeableLocalPower_def, exchangeableLocalPower_def]
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1))
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have heq : (fun z : Fin 1 → ℝ ↦
      stdNormalCdf (h / Real.sqrt (∑ k : Fin 1, (1 : ℝ) * (ρ₀ * z k ^ 2 + 1 - ρ₀)) - zα)) =
      (fun x : ℝ ↦ stdNormalCdf (h / Real.sqrt (ρ₀ * x ^ 2 + 1 - ρ₀) - zα)) ∘
        Function.eval (0 : Fin 1) := by
    ext z
    simp
  rw [heq]
  have hf_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ stdNormalCdf (h / Real.sqrt (ρ₀ * x ^ 2 + 1 - ρ₀) - zα))
      (Measure.map (Function.eval (0 : Fin 1))
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
    rw [hmp.map_eq]
    exact (measurable_stdNormalCdf_div_sqrt
      (((measurable_const.mul (measurable_id.pow_const 2)).add measurable_const).sub
        measurable_const) h zα).aestronglyMeasurable
  exact (integral_map hmp.measurable.aemeasurable hf_meas).symm.trans (by rw [hmp.map_eq])

end BlockSpectral

/-! ### 2. Non-Asymptotic Coupling Bound (`localPower_blockDiag_sub_le`) -/

section BlockPowerCoupling

private lemma integrable_stdNormalCdf_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) (h_alt zα : ℝ) :
    Integrable (fun ω ↦ stdNormalCdf (h_alt / Real.sqrt (g ω) - zα)) P := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
  · exact (continuous_stdNormalCdf.measurable.comp_aemeasurable
      ((aemeasurable_const.div (continuous_sqrt.measurable.comp_aemeasurable
        hg.aemeasurable)).sub aemeasurable_const)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
    exact cdf_le_one _ _

private lemma abs_stdNormalCdf_sub_le (x y : ℝ) :
    (|stdNormalCdf x - stdNormalCdf y| ≤ |x - y| / Real.sqrt (2 * π)) := by
  rw [stdNormalCdf_def, stdNormalCdf_def]
  have h := ProbabilityTheory.abs_cdf_gaussianReal_sub_le 0 one_ne_zero x y
  simpa [div_eq_inv_mul, mul_comm] using h

private lemma blockDiag_tail_branch_bound {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS_meas : Measurable S)
    {M : ℝ}
    (h_tail : P.real {ω | Real.log n / (2 * blockConcConst) < S ω - M} ≤ 1 / Real.sqrt n)
    {L : Ω → ℝ} {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hL_pos : ∀ ω ∈ E_good, 0 < L ω)
    (hL_le : ∀ ω ∈ E_good, L ω ≤ S ω + 3 / 2)
    (hM_le : M ≤ 1) (hn_exp : Real.exp 2 ≤ (n : ℝ))
    {h_alt zα : ℝ} (hh : 0 ≤ h_alt)
    (hh_large : (zα + Real.sqrt (Real.log n)) *
        Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) < h_alt)
    (hL_meas : Measurable L) :
    ∫ ω in E_good, stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) ∂P ≤
      1 / Real.sqrt n + 1 / Real.sqrt (2 * π * n) := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) hn_exp
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : 2 ≤ Real.log n := by
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 2) hn_pos).2 hn_exp
  have hslog_ge : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr (by linarith)
  have hslog_pos : 0 < Real.sqrt (Real.log n) := by positivity
  let A : Set Ω := {ω | Real.log n / (2 * blockConcConst) < S ω - M}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (hS_meas.sub measurable_const)
  let f : Ω → ℝ := fun ω ↦ stdNormalCdf (zα - h_alt / Real.sqrt (L ω))
  have hf_int : Integrable f P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact continuous_stdNormalCdf.measurable.comp
        (measurable_const.sub (measurable_const.div (continuous_sqrt.measurable.comp hL_meas)))
    · dsimp only [f]
      rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
      exact cdf_le_one _ _
  have hf_le1 (ω : Ω) : f ω ≤ 1 := by dsimp only [f]; rw [stdNormalCdf_def]; exact cdf_le_one _ _
  have hsplit : ∫ ω in E_good, f ω ∂P =
      (∫ ω in E_good ∩ A, f ω ∂P) + ∫ ω in E_good ∩ Aᶜ, f ω ∂P := by
    have hdisj : Disjoint (E_good ∩ A) (E_good ∩ Aᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hunion : E_good ∩ A ∪ E_good ∩ Aᶜ = E_good := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [← setIntegral_union hdisj (hE_meas.inter hA_meas.compl)
      hf_int.integrableOn hf_int.integrableOn, hunion]
  have h_part1 : ∫ ω in E_good ∩ A, f ω ∂P ≤ 1 / Real.sqrt n := by
    calc
      ∫ ω in E_good ∩ A, f ω ∂P ≤ ∫ _ω in E_good ∩ A, (1 : ℝ) ∂P :=
        setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by finiteness))
          (hE_meas.inter hA_meas) fun ω _ ↦ hf_le1 ω
      _ = P.real (E_good ∩ A) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ P.real A := measureReal_mono Set.inter_subset_right (measure_ne_top P _)
      _ ≤ 1 / Real.sqrt n := h_tail
  have h_part2 : ∫ ω in E_good ∩ Aᶜ, f ω ∂P ≤ 1 / Real.sqrt (2 * π * n) := by
    have hc6 := blockConcConst_pos
    let B : ℝ := Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst))
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have hpt (ω : Ω) (hω : ω ∈ E_good ∩ Aᶜ) : f ω ≤ 1 / Real.sqrt (2 * π * n) := by
      rw [Set.mem_inter_iff, Set.mem_compl_iff] at hω
      have hAc : S ω - M ≤ Real.log n / (2 * blockConcConst) := not_lt.mp hω.2
      have hL_upper : L ω ≤ 5 / 2 + Real.log n / (2 * blockConcConst) := by
        linarith [hL_le ω hω.1]
      have hsL_pos : 0 < Real.sqrt (L ω) := Real.sqrt_pos.mpr (hL_pos ω hω.1)
      have hsL_le : Real.sqrt (L ω) ≤ B := Real.sqrt_le_sqrt hL_upper
      have hdiv_ge : h_alt / B ≤ h_alt / Real.sqrt (L ω) := by
        rcases eq_or_lt_of_le hh with rfl | hh_pos
        · simp
        · exact div_le_div_of_nonneg_left hh_pos.le hsL_pos hsL_le
      have harg_le : zα - h_alt / Real.sqrt (L ω) ≤ -Real.sqrt (Real.log n) := by
        have hB_le : zα + Real.sqrt (Real.log n) ≤ h_alt / B := (le_div_iff₀ hB_pos).mpr hh_large.le
        linarith
      have hcdf_le : f ω ≤ stdNormalTail (Real.sqrt (Real.log n)) := by
        dsimp only [f]
        rw [show zα - h_alt / Real.sqrt (L ω) = -(h_alt / Real.sqrt (L ω) - zα) by ring,
          ← stdNormalTail_eq_cdf_neg]
        exact antitone_stdNormalTail (by linarith)
      have hmills := stdNormalTail_le_div_mul_pdf hslog_pos
      have hpdf : stdNormalPdf (Real.sqrt (Real.log n)) =
          (Real.sqrt (2 * π))⁻¹ * (Real.sqrt n)⁻¹ := by
        rw [stdNormalPdf_def, gaussianPDFReal_def]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        rw [Real.sq_sqrt (by linarith),
          show -Real.log n / 2 = Real.log n * (-(1 / 2 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      rw [hpdf] at hmills
      have hinv_le : 1 / Real.sqrt (Real.log n) ≤ 1 := div_le_one_of_le₀ hslog_ge (by positivity)
      calc
        f ω ≤ stdNormalTail (Real.sqrt (Real.log n)) := hcdf_le
        _ ≤ (1 / Real.sqrt (Real.log n)) * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt n)⁻¹) := hmills
        _ ≤ 1 * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt n)⁻¹) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 1 / Real.sqrt (2 * π * n) := by
            rw [one_mul, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), one_div, mul_inv]
    calc
      ∫ ω in E_good ∩ Aᶜ, f ω ∂P ≤ ∫ _ω in E_good ∩ Aᶜ, 1 / Real.sqrt (2 * π * n) ∂P :=
        setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by finiteness))
          (hE_meas.inter hA_meas.compl) hpt
      _ = P.real (E_good ∩ Aᶜ) * (1 / Real.sqrt (2 * π * n)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (1 / Real.sqrt (2 * π * n)) :=
          mul_le_mul_of_nonneg_right
            ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans
              (by rw [probReal_univ])) (by positivity)
      _ = 1 / Real.sqrt (2 * π * n) := one_mul _
  linarith [hsplit, h_part1, h_part2]

private lemma integrable_coord_sq_of_hasLaw_pi_gaussian {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Fin m → ℝ}
    (hX : HasLaw X (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) P) (k : Fin m) :
    Integrable (fun ω ↦ X ω k ^ 2) P := by
  have hmp : MeasurePreserving (Function.eval k)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) k
  have hk_law : HasLaw (fun ω ↦ X ω k) (gaussianReal 0 1) P :=
    HasLaw.comp ⟨(measurable_pi_apply k).aemeasurable, hmp.map_eq⟩ hX
  have hsq_law : HasLaw (fun ω ↦ X ω k ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    simpa only [Function.comp_def, TauCeti.Probability.gaussianReal_map_sq] using
      (HasLaw.comp ⟨(continuous_pow 2).measurable.aemeasurable,
        TauCeti.Probability.gaussianReal_map_sq⟩ hk_law)
  have hint : Integrable (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1) := by
    have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
      (k := 1) zero_lt_one 1).2 (by norm_num)
    simp only [Real.rpow_one] at h1
    exact h1
  exact (integrable_map_measure aestronglyMeasurable_id hsq_law.aemeasurable).mp
    (by rwa [hsq_law.map_eq])

private lemma blockDiag_small_h_pointwise {h_alt zα L R S_blk S_r res m_r : ℝ}
    (hh : 0 ≤ h_alt) (hc_pos : 0 < m_r) (hR_ge : m_r ≤ R)
    (hL_ge : (1 / 2 : ℝ) * m_r ≤ L) (hL_eq : L = S_blk + res) (hR_eq : R = S_r + m_r) :
    (|stdNormalCdf (h_alt / Real.sqrt L - zα) - stdNormalCdf (h_alt / Real.sqrt R - zα)| ≤
      (h_alt / (Real.sqrt π * m_r)) *
        (|S_blk - S_r| / Real.sqrt R + |res - m_r| / Real.sqrt R)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hR_pos : 0 < R := lt_of_lt_of_le hc_pos hR_ge
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have h_lip := abs_stdNormalCdf_sub_le (h_alt / Real.sqrt L - zα) (h_alt / Real.sqrt R - zα)
  have h_arg_eq : |(h_alt / Real.sqrt L - zα) - (h_alt / Real.sqrt R - zα)| =
      h_alt * |Real.sqrt R - Real.sqrt L| / (Real.sqrt L * Real.sqrt R) := by
    have hrew : (h_alt / Real.sqrt L - zα) - (h_alt / Real.sqrt R - zα) =
        h_alt * (Real.sqrt R - Real.sqrt L) / (Real.sqrt L * Real.sqrt R) := by
      field_simp [hsL_pos.ne', hsR_pos.ne']
      ring
    rw [hrew, abs_div, abs_mul, abs_of_nonneg hh, abs_of_pos (mul_pos hsL_pos hsR_pos)]
  have h_sq_diff : |Real.sqrt R - Real.sqrt L| ≤ |R - L| / Real.sqrt R := by
    have hmul : (Real.sqrt R - Real.sqrt L) * (Real.sqrt R + Real.sqrt L) = R - L := by
      rw [show (Real.sqrt R - Real.sqrt L) * (Real.sqrt R + Real.sqrt L) =
          Real.sqrt R ^ 2 - Real.sqrt L ^ 2 by ring,
        Real.sq_sqrt hR_pos.le, Real.sq_sqrt hL_pos.le]
    have hsum_pos : 0 < Real.sqrt R + Real.sqrt L := add_pos hsR_pos hsL_pos
    have heq : |Real.sqrt R - Real.sqrt L| = |R - L| / (Real.sqrt R + Real.sqrt L) := by
      rw [← hmul, abs_mul, abs_of_pos hsum_pos]
      field_simp [hsum_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsR_pos (by linarith [hsL_pos])
  have hden_lo : m_r / Real.sqrt 2 ≤ Real.sqrt L * Real.sqrt R := by
    have h1 : Real.sqrt (m_r / 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt m_r ≤ Real.sqrt R := Real.sqrt_le_sqrt hR_ge
    have heq_den : Real.sqrt (m_r / 2) * Real.sqrt m_r = m_r / Real.sqrt 2 := by
      rw [Real.sqrt_div hc_pos.le, div_mul_eq_mul_div, Real.mul_self_sqrt hc_pos.le]
    calc
      m_r / Real.sqrt 2 = Real.sqrt (m_r / 2) * Real.sqrt m_r := heq_den.symm
      _ ≤ Real.sqrt L * Real.sqrt R :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_rl_tri : |R - L| ≤ |S_blk - S_r| + |res - m_r| := by
    have hrew : R - L = -(S_blk - S_r) + -(res - m_r) := by rw [hL_eq, hR_eq]; ring
    rw [hrew]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_neg]
  calc
    |stdNormalCdf (h_alt / Real.sqrt L - zα) - stdNormalCdf (h_alt / Real.sqrt R - zα)|
        ≤ (h_alt * |Real.sqrt R - Real.sqrt L| / (Real.sqrt L * Real.sqrt R)) /
            Real.sqrt (2 * π) := by rwa [h_arg_eq] at h_lip
    _ ≤ (h_alt * (|R - L| / Real.sqrt R) / (m_r / Real.sqrt 2)) / Real.sqrt (2 * π) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h_sq_diff hh)
          (by positivity) hden_lo
    _ = (h_alt / (Real.sqrt π * m_r)) * (|R - L| / Real.sqrt R) := by
        rw [Real.sqrt_mul zero_le_two]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
          (Real.sqrt_pos.mpr Real.pi_pos).ne', hc_pos.ne', hsR_pos.ne']
    _ ≤ (h_alt / (Real.sqrt π * m_r)) *
          (|S_blk - S_r| / Real.sqrt R + |res - m_r| / Real.sqrt R) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← add_div]
        exact div_le_div_of_nonneg_right h_rl_tri hsR_pos.le

private lemma blockDiag_small_h_combine {K : ℕ} {n : ℝ} (hn_pos : 0 < n) (hlog_ge1 : 1 ≤ Real.log n)
    {zα c_min r_min m_r h_alt eA eB : ℝ} (hc_min0 : 0 < c_min) (hc_ge : c_min ≤ m_r)
    (hr_min_pos : 0 < r_min) (hr_min_le_one : r_min ≤ 1)
    (hh : 0 ≤ h_alt) (heA_nn : 0 ≤ eA)
    (heA : eA ≤ Real.sqrt ((K : ℝ) / (n * r_min)))
    (heB : eB ≤ (20 / (Real.sqrt 3 * blockConcConst)) *
      (Real.sqrt m_r / (r_min * Real.sqrt n)))
    (h_alt_le : h_alt ≤
      ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) * Real.log n) :
    (h_alt / (Real.sqrt π * m_r)) * (eA + eB) ≤
      (4 + ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
        (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
          20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))) *
        Real.log n / Real.sqrt n := by
  have hc_pos : 0 < m_r := lt_of_lt_of_le hc_min0 hc_ge
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hc6 : 0 < blockConcConst := blockConcConst_pos
  set M_alt : ℝ := (max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))
  have hM_nn : 0 ≤ M_alt := by positivity [le_max_right zα (0 : ℝ)]
  have hterm1_bd : (h_alt / (Real.sqrt π * m_r)) * eA ≤
      M_alt * (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min)) * Real.log n / Real.sqrt n := by
    have h1 : eA ≤ Real.sqrt (K : ℝ) / (r_min * Real.sqrt n) := by
      refine heA.trans ?_
      rw [Real.sqrt_div (Nat.cast_nonneg K), Real.sqrt_mul hn_pos.le]
      have hr_sq_le : r_min ≤ Real.sqrt r_min :=
        Real.le_sqrt_of_sq_le (by nlinarith [hr_min_pos, hr_min_le_one])
      rw [mul_comm (Real.sqrt n) (Real.sqrt r_min)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (mul_pos hr_min_pos hsn_pos) (mul_le_mul_of_nonneg_right hr_sq_le hsn_pos.le)
    have hmr_inv : (Real.sqrt π * m_r)⁻¹ ≤ (Real.sqrt π * c_min)⁻¹ :=
      inv_anti₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hc_min0)
        (mul_le_mul_of_nonneg_left hc_ge (Real.sqrt_nonneg _))
    have hpre_nn : 0 ≤ M_alt * Real.log n * (Real.sqrt π * c_min)⁻¹ :=
      mul_nonneg (mul_nonneg hM_nn (by linarith)) (inv_nonneg.mpr (by positivity))
    calc
      (h_alt / (Real.sqrt π * m_r)) * eA
          ≤ (M_alt * Real.log n * (Real.sqrt π * c_min)⁻¹) *
              (Real.sqrt (K : ℝ) / (r_min * Real.sqrt n)) := by
            refine mul_le_mul ?_ h1 heA_nn hpre_nn
            rw [div_eq_mul_inv]
            exact mul_le_mul h_alt_le hmr_inv (inv_nonneg.mpr (by positivity))
              (mul_nonneg hM_nn (by linarith))
      _ = M_alt * (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min)) *
            Real.log n / Real.sqrt n := by ring
  have hterm2_bd : (h_alt / (Real.sqrt π * m_r)) * eB ≤
      M_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min)) *
        Real.log n / Real.sqrt n := by
    have h_eq_mr : Real.sqrt m_r / m_r = (Real.sqrt m_r)⁻¹ := by
      have hm_sq : m_r = Real.sqrt m_r * Real.sqrt m_r := (Real.mul_self_sqrt hc_pos.le).symm
      conv_lhs => rhs; rw [hm_sq]
      field_simp [(Real.sqrt_pos.mpr hc_pos).ne']
    have hmr_inv : (Real.sqrt m_r)⁻¹ ≤ (Real.sqrt c_min)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hc_min0) (Real.sqrt_le_sqrt hc_ge)
    have h3pi : Real.sqrt 3 * Real.sqrt π = Real.sqrt (3 * π) :=
      (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) π).symm
    have h2 : (h_alt / (Real.sqrt π * m_r)) * eB ≤
        (h_alt / (Real.sqrt π * m_r)) * ((20 / (Real.sqrt 3 * blockConcConst)) *
          (Real.sqrt m_r / (r_min * Real.sqrt n))) :=
      mul_le_mul_of_nonneg_left heB (by positivity)
    have h_alg : (h_alt / (Real.sqrt π * m_r)) * ((20 / (Real.sqrt 3 * blockConcConst)) *
          (Real.sqrt m_r / (r_min * Real.sqrt n))) =
        h_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * r_min * Real.sqrt n)) *
          (Real.sqrt m_r)⁻¹ := by
      rw [← h_eq_mr, ← h3pi]
      ring
    calc
      (h_alt / (Real.sqrt π * m_r)) * eB
          ≤ h_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * r_min * Real.sqrt n)) *
              (Real.sqrt m_r)⁻¹ := h2.trans_eq h_alg
      _ ≤ (M_alt * Real.log n) *
            (20 / (Real.sqrt (3 * π) * blockConcConst * r_min * Real.sqrt n)) *
            (Real.sqrt c_min)⁻¹ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h_alt_le (by positivity)) hmr_inv
              (by positivity) (mul_nonneg (mul_nonneg hM_nn (by linarith)) (by positivity))
      _ = M_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min)) *
            Real.log n / Real.sqrt n := by ring
  have h4_nn : 0 ≤ 4 * Real.log n / Real.sqrt n := by
    have h1 : 0 ≤ Real.log n := by linarith
    positivity
  rw [mul_add]
  refine (add_le_add hterm1_bd hterm2_bd).trans ?_
  calc
    M_alt * (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min)) * Real.log n / Real.sqrt n +
        M_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min)) *
          Real.log n / Real.sqrt n
        ≤ 4 * Real.log n / Real.sqrt n +
            (M_alt * (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min)) *
              Real.log n / Real.sqrt n +
              M_alt * (20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min)) *
                Real.log n / Real.sqrt n) := le_add_of_nonneg_left h4_nn
    _ = _ := by ring

/-- Non-asymptotic coupling bound comparing the general local power $\pi(h, V)$ for a
block-diagonal exchangeable matrix $V$ with the limiting block-exchangeable Gaussian power
$\pi(h, \rho_1, \dots, \rho_K, r_1, \dots, r_K)$ via Lemmas S.15--S.17. -/
theorem localPower_blockDiag_sub_le {K n : ℕ} [NeZero K] (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ r : Fin K → ℝ) (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min))
    (hr_mem : ∀ k : Fin K, r k ∈ Set.Ioc 0 1) (hr_sum : ∑ k : Fin K, r k = 1)
    (hblk_diff : ∀ k : Fin K, |(blk k : ℝ) / n - r k| ≤ 1 / Real.sqrt n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → Fin n → ℝ} (hw_law : HasLaw w (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P)
    (hn_exp : Real.exp 2 ≤ (n : ℝ))
    (hn_lb : (4 / Finset.univ.inf' Finset.univ_nonempty r) ^ 2 ≤ (n : ℝ))
    (zα h_alt : ℝ) (hh : 0 ≤ h_alt) :
    let e := finCongr hblk_sum
    let V := (blockDiagCorrMatrix blk ρ).reindex e e
    let r_min := Finset.univ.inf' Finset.univ_nonempty r
    let C_B : ℝ :=
      4 * (K : ℝ) / (blockConcConst * r_min) + 4 +
      ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
        (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
          20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))
    |localPower h_alt zα P V w - blockExchangeableLocalPower h_alt zα ρ r| ≤
      C_B * Real.log n / Real.sqrt n := by
  suffices hmain :
      ∀ (w₀ : Ω → Fin n → ℝ), Measurable w₀ →
        HasLaw w₀ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P →
        let e := finCongr hblk_sum
        let V := (blockDiagCorrMatrix blk ρ).reindex e e
        let r_min := Finset.univ.inf' Finset.univ_nonempty r
        let C_B : ℝ :=
          4 * (K : ℝ) / (blockConcConst * r_min) + 4 +
          ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
            (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
              20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))
        |localPower h_alt zα P V w₀ - blockExchangeableLocalPower h_alt zα ρ r| ≤
          C_B * Real.log n / Real.sqrt n by
    dsimp only
    have hw_ae : w =ᵐ[P] hw_law.aemeasurable.mk w := hw_law.aemeasurable.ae_eq_mk
    have h_loc_eq :
        localPower h_alt zα P ((blockDiagCorrMatrix blk ρ).reindex (finCongr hblk_sum)
          (finCongr hblk_sum)) w =
        localPower h_alt zα P ((blockDiagCorrMatrix blk ρ).reindex (finCongr hblk_sum)
          (finCongr hblk_sum)) (hw_law.aemeasurable.mk w) := by
      simp only [localPower_def]
      exact integral_congr_ae (hw_ae.mono fun ω hω ↦ by simp only [hω])
    rw [h_loc_eq]
    exact hmain (hw_law.aemeasurable.mk w) hw_law.aemeasurable.measurable_mk
      (hw_law.congr hw_ae.symm)
  clear hw_law w
  intro w hw_meas hw_law
  dsimp only
  set r_min := Finset.univ.inf' Finset.univ_nonempty r
  have hr_pos (k : Fin K) : 0 < r k := (hr_mem k).1
  have hr_le (k : Fin K) : r k ≤ 1 := (hr_mem k).2
  have hr_min_le (k : Fin K) : r_min ≤ r k := Finset.inf'_le r (Finset.mem_univ k)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_pos k
  have hr_min_le_one : r_min ≤ 1 := (hr_min_le 0).trans (hr_le 0)
  have hρ_mem (k : Fin K) : ρ k ∈ Set.Ico 0 1 := ⟨(hρ k).1, by linarith [(hρ k).2, hc_min.1]⟩
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) hn_exp
  have hn1 : 1 ≤ n := by
    have hexp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) (hexp2.trans hn_exp))
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : 2 ≤ Real.log n := by
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 2) hn_pos).2 hn_exp
  have hlog_ge1 : 1 ≤ Real.log n := by linarith
  have hslog_ge : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr hlog_ge1
  have hinv_sn : 1 / Real.sqrt n ≤ r_min / 4 := by
    have h1 : 4 / r_min ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn_lb
    rw [div_le_div_iff₀ hsn_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_le_iff₀ hr_min_pos).mp h1]
  have hblk_pos (k : Fin K) : 1 ≤ blk k := by
    have h1 : 1 / Real.sqrt n ≤ r k / 4 := by linarith [hinv_sn, hr_min_le k]
    have h2 : r k - 1 / Real.sqrt n ≤ (blk k : ℝ) / n := by
      have := (neg_le_abs _).trans (hblk_diff k)
      linarith
    have h3 : (0 : ℝ) < (blk k : ℝ) / n := by linarith [hr_pos k]
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn_pos).mp h3))
  let e := finCongr hblk_sum
  let V := (blockDiagCorrMatrix blk ρ).reindex e e
  let lamRes := (blockDiagResidualMatrix blk ρ).reindex e e
  let w' : Ω → Fin (∑ k : Fin K, blk k) → ℝ := fun ω ↦ w ω ∘ e
  let Z_blk : Ω → Fin K → ℝ := fun ω ↦ blockSubMeanZ blk (w' ω)
  have hw'_law : HasLaw w' (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    hasLaw_comp_finCongr hblk_sum hw_law
  have hZ_law : HasLaw Z_blk (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P :=
    hasLaw_blockSubMeanZ_pi_gaussianReal blk hblk_pos hw'_law
  let L : Ω → ℝ := fun ω ↦ errorQuadStat V (w ω)
  let R : Ω → ℝ := fun ω ↦ ∑ k : Fin K, r k * (ρ k * Z_blk ω k ^ 2 + 1 - ρ k)
  let S_blk : Ω → ℝ := fun ω ↦ ∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2
  let S_r : Ω → ℝ := fun ω ↦ ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2
  let m_r : ℝ := ∑ k : Fin K, r k * (1 - ρ k)
  have hc_ge : c_min ≤ m_r := by
    calc
      c_min = ∑ k : Fin K, r k * c_min := by rw [← Finset.sum_mul, hr_sum, one_mul]
      _ ≤ m_r := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (by linarith [(hρ k).2]) (hr_pos k).le
  have hc_pos : 0 < m_r := lt_of_lt_of_le hc_min.1 hc_ge
  have hm_r_le1 : m_r ≤ 1 := by
    calc
      m_r ≤ ∑ k : Fin K, r k * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [(hρ k).1]) (hr_pos k).le
      _ = 1 := by simp [hr_sum]
  have hL_eq (ω : Ω) : L ω = S_blk ω + (w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n := by
    dsimp only [L, S_blk]
    rw [errorQuadStat_def, dotProduct_reindex_mulVec e (blockDiagCorrMatrix blk ρ) (w ω),
      dotProduct_blockDiagCorrMatrix_mulVec blk ρ (w' ω), add_div, Finset.sum_div,
      dotProduct_reindex_mulVec e (blockDiagResidualMatrix blk ρ) (w ω)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hR_eq (ω : Ω) : R ω = S_r ω + m_r := by
    dsimp only [R, S_r, m_r]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hL_meas : Measurable L := by
    dsimp only [L]
    simp only [errorQuadStat_def]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i : Measurable fun w₀ : Fin n → ℝ ↦ w₀ i).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (measurable_pi_apply k : Measurable fun w₀ : Fin n → ℝ ↦ w₀ k))).div_const _).comp
      hw_meas
  have hw'_meas : Measurable w' :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply (e j)).comp hw_meas
  have hZ_meas : Measurable Z_blk := (measurable_blockSubMeanZ blk).comp hw'_meas
  have hS_blk_meas : Measurable S_blk :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).pow_const 2 |>.comp hZ_meas)
  have hS_r_meas : Measurable S_r :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).pow_const 2 |>.comp hZ_meas)
  have hR_meas : Measurable R :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (((measurable_const.mul
        ((measurable_pi_apply k).pow_const 2 |>.comp hZ_meas)).add measurable_const).sub
        measurable_const)
  have hlamRes_meas : Measurable (fun ω ↦ (w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i : Measurable fun w₀ : Fin n → ℝ ↦ w₀ i).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (measurable_pi_apply k : Measurable fun w₀ : Fin n → ℝ ↦ w₀ k))).div_const _).comp
      hw_meas
  have h_coupling :
      blockExchangeableLocalPower h_alt zα ρ r =
        ∫ ω, stdNormalCdf (h_alt / Real.sqrt (R ω) - zα) ∂P := by
    rw [blockExchangeableLocalPower_def, ← hZ_law.map_eq]
    exact integral_map hZ_law.aemeasurable (by
      rw [hZ_law.map_eq]
      exact (measurable_stdNormalCdf_div_sqrt (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).add
          measurable_const).sub measurable_const)) h_alt zα).aestronglyMeasurable)
  let fL : Ω → ℝ := fun ω ↦ stdNormalCdf (h_alt / Real.sqrt (L ω) - zα)
  let fR : Ω → ℝ := fun ω ↦ stdNormalCdf (h_alt / Real.sqrt (R ω) - zα)
  have hfL_int : Integrable fL P :=
    integrable_stdNormalCdf_comp hL_meas.aestronglyMeasurable h_alt zα
  have hfR_int : Integrable fR P :=
    integrable_stdNormalCdf_comp hR_meas.aestronglyMeasurable h_alt zα
  have hdiff_int : Integrable (fun ω ↦ |fL ω - fR ω|) P := (hfL_int.sub hfR_int).abs
  let E₁ : Set Ω := {ω | (1 / 2 : ℝ) * m_r < |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - m_r|}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hlamRes_meas.sub measurable_const))
  have hE₁_prob : P.real E₁ ≤ 2 * (K : ℝ) * Real.exp (-blockConcConst * r_min * n) :=
    prob_blockDiagResidual_abs_sub_gt_le blk hblk_sum ρ r hρ_mem hr_mem hblk_diff hw_law hn_lb
  have h_split_exp :
      |localPower h_alt zα P V w - blockExchangeableLocalPower h_alt zα ρ r| ≤
        2 * P.real E₁ + ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P := by
    rw [localPower_def, h_coupling, ← integral_sub hfL_int hfR_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hsplit : ∫ ω, |fL ω - fR ω| ∂P =
        (∫ ω in E₁, |fL ω - fR ω| ∂P) + ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P := by
      rw [← setIntegral_union disjoint_compl_right hE₁_meas.compl
        hdiff_int.integrableOn hdiff_int.integrableOn, Set.union_compl_self, setIntegral_univ]
    have hpt2 (ω : Ω) : |fL ω - fR ω| ≤ 2 := by
      refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
      · dsimp only [fL]
        rw [abs_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
        exact cdf_le_one _ _
      · dsimp only [fR]
        rw [abs_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _), stdNormalCdf_def]
        exact cdf_le_one _ _
    have hE₁_int : ∫ ω in E₁, |fL ω - fR ω| ∂P ≤ 2 * P.real E₁ := by
      calc
        ∫ ω in E₁, |fL ω - fR ω| ∂P ≤ ∫ _ω in E₁, (2 : ℝ) ∂P :=
          setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const (by finiteness))
            hE₁_meas fun ω _ ↦ hpt2 ω
        _ = P.real E₁ * 2 := by rw [setIntegral_const, smul_eq_mul]
        _ = 2 * P.real E₁ := mul_comm _ _
    linarith [hsplit, hE₁_int]
  have h_exp_bd :
      2 * P.real E₁ ≤ (4 * (K : ℝ) / (blockConcConst * r_min)) * Real.log n / Real.sqrt n := by
    have hcr_pos : 0 < blockConcConst * r_min := mul_pos blockConcConst_pos hr_min_pos
    have hexp_inv : Real.exp (-blockConcConst * r_min * n) ≤
        1 / (blockConcConst * r_min * Real.sqrt n) := by
      have h1 : blockConcConst * r_min * n ≤ Real.exp (blockConcConst * r_min * n) := by
        linarith [Real.add_one_le_exp (blockConcConst * r_min * n)]
      have h2 : Real.exp (-(blockConcConst * r_min * n)) ≤ 1 / (blockConcConst * r_min * n) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) h1
      have h2' : Real.exp (-blockConcConst * r_min * n) ≤ 1 / (blockConcConst * r_min * n) := by
        simpa [neg_mul] using h2
      have hsn_le_n : Real.sqrt n ≤ (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
      have h3 : 1 / (blockConcConst * r_min * n) ≤ 1 / (blockConcConst * r_min * Real.sqrt n) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsn_le_n hcr_pos.le)
      exact h2'.trans h3
    calc
      2 * P.real E₁ ≤ 2 * (2 * (K : ℝ) * Real.exp (-blockConcConst * r_min * n)) :=
        mul_le_mul_of_nonneg_left hE₁_prob zero_le_two
      _ = 4 * (K : ℝ) * Real.exp (-blockConcConst * r_min * n) := by ring
      _ ≤ 4 * (K : ℝ) * (1 / (blockConcConst * r_min * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (4 * (K : ℝ) / (blockConcConst * r_min)) * 1 / Real.sqrt n := by ring
      _ ≤ (4 * (K : ℝ) / (blockConcConst * r_min)) * Real.log n / Real.sqrt n := by gcongr
  have hS_blk_nn (ω : Ω) : 0 ≤ S_blk ω :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by positivity) (hρ k).1) (sq_nonneg _)
  have hS_r_nn (ω : Ω) : 0 ≤ S_r ω :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hr_pos k).le (hρ k).1) (sq_nonneg _)
  have hR_ge (ω : Ω) : m_r ≤ R ω := by rw [hR_eq]; linarith [hS_r_nn ω]
  have hR_pos (ω : Ω) : 0 < R ω := lt_of_lt_of_le hc_pos (hR_ge ω)
  have hE₁c_bounds (ω : Ω) (hω : ω ∈ E₁ᶜ) :
      (1 / 2 : ℝ) * m_r ≤ L ω ∧ 0 < L ω ∧ L ω ≤ S_blk ω + 3 / 2 := by
    dsimp only [E₁] at hω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    have hle := not_lt.mp hω
    have habs := abs_le.mp hle
    have hL_ge : (1 / 2 : ℝ) * m_r ≤ L ω := by rw [hL_eq]; linarith [hS_blk_nn ω]
    have hL_pos : 0 < L ω := lt_of_lt_of_le (by positivity) hL_ge
    have hL_ub : L ω ≤ S_blk ω + 3 / 2 := by rw [hL_eq]; linarith [hm_r_le1]
    exact ⟨hL_ge, hL_pos, hL_ub⟩
  have hI₁_bd : ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P ≤
      (4 + ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
        (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
          20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))) *
        Real.log n / Real.sqrt n := by
    by_cases h_case :
        (zα + Real.sqrt (Real.log n)) *
          Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) < h_alt
    · -- Case 1: large `h_alt`
      have h_sub (ω : Ω) : |fL ω - fR ω| ≤
          stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) +
            stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) := by
        have hsym1 : fL ω = 1 - stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) := by
          dsimp only [fL]
          rw [stdNormalCdf_def, stdNormalCdf_def,
            ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
          congr 1; ring
        have hsym2 : fR ω = 1 - stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) := by
          dsimp only [fR]
          rw [stdNormalCdf_def, stdNormalCdf_def,
            ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
          congr 1; ring
        rw [hsym1, hsym2, show (1 - stdNormalCdf (zα - h_alt / Real.sqrt (L ω))) -
            (1 - stdNormalCdf (zα - h_alt / Real.sqrt (R ω))) =
            stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) -
              stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) by ring]
        have h1 : 0 ≤ stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) := by
          rw [stdNormalCdf_def]; exact cdf_nonneg _ _
        have h2 : 0 ≤ stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) := by
          rw [stdNormalCdf_def]; exact cdf_nonneg _ _
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hS_blk_sum : ∑ k : Fin K, (blk k : ℝ) / n * ρ k ≤ 1 := by
        calc
          ∑ k : Fin K, (blk k : ℝ) / n * ρ k ≤ ∑ k : Fin K, (blk k : ℝ) / n * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hρ_mem k).2.le (by positivity)
          _ = (∑ k : Fin K, (blk k : ℝ)) / n := by simp [Finset.sum_div]
          _ = 1 := by exact_mod_cast (by rw [← Nat.cast_sum, hblk_sum, div_self hn_pos.ne'] :
            (∑ k : Fin K, (blk k : ℝ)) / n = 1)
      have hS_r_sum : ∑ k : Fin K, r k * ρ k ≤ 1 := by
        calc
          ∑ k : Fin K, r k * ρ k ≤ ∑ k : Fin K, r k * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hρ_mem k).2.le (hr_pos k).le
          _ = 1 := by simp [hr_sum]
      have h17 := prob_blockWeight_chiSq_sub_gt_le blk hblk_sum hn_exp c_min hc_min ρ hρ r
        hr_mem hr_sum hZ_law
      have hI2 : ∫ ω in E₁ᶜ, stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) ∂P ≤
          1 / Real.sqrt n + 1 / Real.sqrt (2 * π * n) :=
        blockDiag_tail_branch_bound hS_blk_meas h17.2 hE₁_meas.compl
          (fun ω hω ↦ (hE₁c_bounds ω hω).2.1) (fun ω hω ↦ (hE₁c_bounds ω hω).2.2)
          hS_blk_sum hn_exp hh h_case hL_meas
      have hI3 : ∫ ω in E₁ᶜ, stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) ∂P ≤
          1 / Real.sqrt n + 1 / Real.sqrt (2 * π * n) :=
        blockDiag_tail_branch_bound hS_r_meas h17.1 hE₁_meas.compl
          (fun ω _ ↦ hR_pos ω) (fun ω _ ↦ by rw [hR_eq]; linarith [hm_r_le1])
          hS_r_sum hn_exp hh h_case hR_meas
      have hint_L : Integrable (fun ω ↦ stdNormalCdf (zα - h_alt / Real.sqrt (L ω))) P := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
        · exact (continuous_stdNormalCdf.measurable.comp
            (measurable_const.sub (measurable_const.div
              (continuous_sqrt.measurable.comp hL_meas)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _),
            stdNormalCdf_def]
          exact cdf_le_one _ _
      have hint_R : Integrable (fun ω ↦ stdNormalCdf (zα - h_alt / Real.sqrt (R ω))) P := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
        · exact (continuous_stdNormalCdf.measurable.comp
            (measurable_const.sub (measurable_const.div
              (continuous_sqrt.measurable.comp hR_meas)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by rw [stdNormalCdf_def]; exact cdf_nonneg _ _),
            stdNormalCdf_def]
          exact cdf_le_one _ _
      have h_int_sum : ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P ≤ 4 / Real.sqrt n := by
        have h1 : ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P ≤
            (∫ ω in E₁ᶜ, stdNormalCdf (zα - h_alt / Real.sqrt (L ω)) ∂P) +
              ∫ ω in E₁ᶜ, stdNormalCdf (zα - h_alt / Real.sqrt (R ω)) ∂P := by
          rw [← integral_add hint_L.integrableOn hint_R.integrableOn]
          exact setIntegral_mono_on hdiff_int.integrableOn
            (hint_L.integrableOn.add hint_R.integrableOn) hE₁_meas.compl fun ω _ ↦ h_sub ω
        have h2pi_ge : (1 : ℝ) ≤ Real.sqrt (2 * π * n) := by
          have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
          exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h2pi h1n)
        have h_sn_pi : 1 / Real.sqrt (2 * π * n) ≤ 1 / Real.sqrt n := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
          have h12 : (1 : ℝ) ≤ Real.sqrt (2 * π) :=
            Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
          exact div_le_div_of_nonneg_left zero_le_one hsn_pos
            (le_mul_of_one_le_left hsn_pos.le h12)
        rw [show (4 : ℝ) / Real.sqrt n = 4 * (1 / Real.sqrt n) by ring]
        linarith
      have h_nonneg : 0 ≤ ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
          (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
            20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min)) := by
        have hc6 := blockConcConst_pos
        have hc0 := hc_min.1
        positivity [le_max_right zα (0 : ℝ)]
      calc
        ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P ≤ 4 * 1 / Real.sqrt n := by simpa using h_int_sum
        _ ≤ 4 * Real.log n / Real.sqrt n := by gcongr
        _ ≤ _ := by
            have hle : 4 * Real.log n ≤ (4 + ((max zα 0 + 1) *
                Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
                (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
                  20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))) *
                Real.log n := by nlinarith [h_nonneg, hlog_ge1]
            exact div_le_div_of_nonneg_right hle hsn_pos.le
    · -- Case 2: small `h_alt`
      have hh_le : h_alt ≤ (zα + Real.sqrt (Real.log n)) *
          Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) := not_lt.mp h_case
      have hc6 := blockConcConst_pos
      have hB_pos : 0 < Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hz_nn : 0 ≤ zα + Real.sqrt (Real.log n) := by
        by_contra hneg
        have hlt : zα + Real.sqrt (Real.log n) < 0 := lt_of_not_ge hneg
        have : (zα + Real.sqrt (Real.log n)) *
            Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) < 0 :=
          mul_neg_of_neg_of_pos hlt hB_pos
        linarith
      have h_alt_bd : h_alt ≤
          ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) * Real.log n := by
        have hza1 : zα + Real.sqrt (Real.log n) ≤ (max zα 0 + 1) * Real.sqrt (Real.log n) := by
          have hz_le : zα ≤ max zα 0 * Real.sqrt (Real.log n) :=
            (le_max_left zα 0).trans (le_mul_of_one_le_right (le_max_right _ _) hslog_ge)
          linarith
        have hrad1 : Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) ≤
            Real.sqrt (5 / 2 + 1 / (2 * blockConcConst)) * Real.sqrt (Real.log n) := by
          rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have h52 : (5 / 2 : ℝ) ≤ 5 / 2 * Real.log n := by linarith
          linarith [show (5 / 2 + 1 / (2 * blockConcConst)) * Real.log n =
            5 / 2 * Real.log n + Real.log n / (2 * blockConcConst) by ring]
        calc
          h_alt ≤ (zα + Real.sqrt (Real.log n)) *
              Real.sqrt (5 / 2 + Real.log n / (2 * blockConcConst)) := hh_le
          _ ≤ ((max zα 0 + 1) * Real.sqrt (Real.log n)) *
              (Real.sqrt (5 / 2 + 1 / (2 * blockConcConst)) * Real.sqrt (Real.log n)) :=
              mul_le_mul hza1 hrad1 hB_pos.le (by positivity [le_max_right zα (0 : ℝ)])
          _ = ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
              (Real.sqrt (Real.log n) * Real.sqrt (Real.log n)) := by ring
          _ = ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) * Real.log n := by
              rw [Real.mul_self_sqrt (by linarith)]
      have hs16 := expectation_blockExchangeable_approx_terms blk hblk_sum ρ r hρ_mem hr_mem
        hblk_diff hw_law hn_lb
      dsimp only at hs16
      let termA : Ω → ℝ := fun ω ↦ |S_blk ω - S_r ω| / Real.sqrt (R ω)
      let termB : Ω → ℝ := fun ω ↦ |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - m_r| / Real.sqrt (R ω)
      have hZsq_int (k : Fin K) : Integrable (fun ω ↦ Z_blk ω k ^ 2) P :=
        integrable_coord_sq_of_hasLaw_pi_gaussian hZ_law k
      have hwsq_int (i : Fin n) : Integrable (fun ω ↦ w ω i ^ 2) P :=
        integrable_coord_sq_of_hasLaw_pi_gaussian hw_law i
      have htermA_int : Integrable termA P := by
        let gA : Ω → ℝ := fun ω ↦
          ∑ k : Fin K, (|((blk k : ℝ) / n - r k) * ρ k| / Real.sqrt m_r) * Z_blk ω k ^ 2
        have hgA_int : Integrable gA P :=
          MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hZsq_int k).const_mul _
        refine Integrable.mono' hgA_int ?_ (ae_of_all _ fun ω ↦ ?_)
        · exact ((continuous_abs.measurable.comp (hS_blk_meas.sub hS_r_meas)).div
            (continuous_sqrt.measurable.comp hR_meas)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
          have hnum : |S_blk ω - S_r ω| ≤
              ∑ k : Fin K, |((blk k : ℝ) / n - r k) * ρ k| * Z_blk ω k ^ 2 := by
            have heq : S_blk ω - S_r ω =
                ∑ k : Fin K, ((blk k : ℝ) / n - r k) * ρ k * Z_blk ω k ^ 2 := by
              dsimp only [S_blk, S_r]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [heq]
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Z_blk ω k))]
          have hden : Real.sqrt m_r ≤ Real.sqrt (R ω) := Real.sqrt_le_sqrt (hR_ge ω)
          have hsmr_pos : 0 < Real.sqrt m_r := Real.sqrt_pos.mpr hc_pos
          calc
            termA ω = |S_blk ω - S_r ω| / Real.sqrt (R ω) := rfl
            _ ≤ (∑ k : Fin K, |((blk k : ℝ) / n - r k) * ρ k| * Z_blk ω k ^ 2) /
                  Real.sqrt m_r :=
                div_le_div₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
                  hnum hsmr_pos hden
            _ = gA ω := by simp only [gA, Finset.sum_div, div_mul_eq_mul_div]
      have htermB_int : Integrable termB P := by
        let gB : Ω → ℝ := fun ω ↦
          ((∑ i : Fin n, ∑ j : Fin n, |lamRes i j| * ((w ω i ^ 2 + w ω j ^ 2) / 2)) / n +
            |m_r|) / Real.sqrt m_r
        have hgB_int : Integrable gB P := by
          have hsum_int : Integrable (fun ω ↦
              ∑ i : Fin n, ∑ j : Fin n, |lamRes i j| * ((w ω i ^ 2 + w ω j ^ 2) / 2)) P :=
            MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
              MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
                (((hwsq_int i).add (hwsq_int j)).div_const 2).const_mul _
          exact ((hsum_int.div_const (n : ℝ)).add (integrable_const |m_r|)).div_const _
        refine Integrable.mono' hgB_int ?_ (ae_of_all _ fun ω ↦ ?_)
        · exact ((continuous_abs.measurable.comp (hlamRes_meas.sub measurable_const)).div
            (continuous_sqrt.measurable.comp hR_meas)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
          have hquad_le : |w ω ⬝ᵥ (lamRes *ᵥ w ω)| ≤
              ∑ i : Fin n, ∑ j : Fin n, |lamRes i j| * ((w ω i ^ 2 + w ω j ^ 2) / 2) := by
            have heq : w ω ⬝ᵥ (lamRes *ᵥ w ω) =
                ∑ i : Fin n, ∑ j : Fin n, lamRes i j * (w ω i * w ω j) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [heq]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_mul]
            nlinarith [sq_nonneg (|w ω i| - |w ω j|), sq_abs (w ω i), sq_abs (w ω j)]
          have hnum : |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - m_r| ≤
              (∑ i : Fin n, ∑ j : Fin n, |lamRes i j| * ((w ω i ^ 2 + w ω j ^ 2) / 2)) / n +
                |m_r| := by
            refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_div, abs_of_pos hn_pos]
            exact div_le_div_of_nonneg_right hquad_le hn_pos.le
          have hden : Real.sqrt m_r ≤ Real.sqrt (R ω) := Real.sqrt_le_sqrt (hR_ge ω)
          have hsmr_pos : 0 < Real.sqrt m_r := Real.sqrt_pos.mpr hc_pos
          exact div_le_div₀ (by positivity) hnum hsmr_pos hden
      have h_pt_small (ω : Ω) (hω : ω ∈ E₁ᶜ) :
          |fL ω - fR ω| ≤ (h_alt / (Real.sqrt π * m_r)) * (termA ω + termB ω) :=
        blockDiag_small_h_pointwise hh hc_pos (hR_ge ω) (hE₁c_bounds ω hω).1
          (hL_eq ω) (hR_eq ω)
      have h_int_small : ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P ≤
          (h_alt / (Real.sqrt π * m_r)) * ((∫ ω, termA ω ∂P) + ∫ ω, termB ω ∂P) := by
        calc
          ∫ ω in E₁ᶜ, |fL ω - fR ω| ∂P
              ≤ ∫ ω in E₁ᶜ, (h_alt / (Real.sqrt π * m_r)) * (termA ω + termB ω) ∂P :=
                setIntegral_mono_on hdiff_int.integrableOn
                  ((htermA_int.add htermB_int).const_mul _).integrableOn hE₁_meas.compl
                  h_pt_small
          _ = (h_alt / (Real.sqrt π * m_r)) *
                ((∫ ω in E₁ᶜ, termA ω ∂P) + ∫ ω in E₁ᶜ, termB ω ∂P) := by
                rw [integral_const_mul,
                  integral_add htermA_int.integrableOn htermB_int.integrableOn]
          _ ≤ (h_alt / (Real.sqrt π * m_r)) * ((∫ ω, termA ω ∂P) + ∫ ω, termB ω ∂P) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
                · exact setIntegral_le_integral htermA_int (ae_of_all _ fun ω ↦ by positivity)
                · exact setIntegral_le_integral htermB_int (ae_of_all _ fun ω ↦ by positivity)
      exact h_int_small.trans (blockDiag_small_h_combine hn_pos hlog_ge1 hc_min.1 hc_ge
        hr_min_pos hr_min_le_one hh (integral_nonneg fun _ ↦ by positivity)
        hs16.1 hs16.2 h_alt_bd)
  refine (h_split_exp.trans (add_le_add h_exp_bd hI₁_bd)).trans_eq ?_
  ring

/-- **Corollary S.1** (`\label{corollary: power pihat_G(h, vecrho, vecr)}`,
`arXiv:2410.05567v1` lines 3026--3044): under Assumption 1 (`RegularityConditions`) with
Gaussian $w_n \sim \mathcal{N}(0, I_n)$ and block-diagonal exchangeable correlation matrix
$V_n = \mathrm{diag}(V_{1,\rho_1}, \dots, V_{1,\rho_K})$ satisfying
$|n_k / n - r_k| \le 1/\sqrt{n}$ and $\rho_k \in [0, 1 - c_{\min}]$,
$|\mathbb{P}(L_j^{-1}\widehat{\beta}_j > z_\alpha) - \pi(h, \rho_1, \dots, \rho_K, r_1, \dots, r_K)|
\lesssim \sqrt{\log n}\max(d_n, \log n) / \sqrt{n}$. -/
theorem blockDiag_exchangeable_power_approx
    {n₀ K : ℕ} [NeZero K] {d : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    (hw_law : ∀ n, n₀ ≤ n → HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n))
    (blk : ℕ → Fin K → ℕ) (hblk_sum : ∀ n, n₀ ≤ n → ∑ k : Fin K, blk n k = n)
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ : Fin K → ℝ) (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min))
    (r : Fin K → ℝ) (hr_mem : ∀ k : Fin K, r k ∈ Set.Ioc 0 1) (hr_sum : ∑ k : Fin K, r k = 1)
    (hblk_diff : ∀ n, n₀ ≤ n → ∀ k : Fin K, |(blk n k : ℝ) / n - r k| ≤ 1 / Real.sqrt n)
    (hV : ∀ n (hn : n₀ ≤ n),
      V n = (blockDiagCorrMatrix (blk n) ρ).reindex
        (finCongr (hblk_sum n hn)) (finCongr (hblk_sum n hn)))
    (zα : ℝ) :
    ∃ C > 0, ∃ N ≥ n₀, ∀ (n : ℕ) [NeZero n], N ≤ n →
        ∀ (j : Fin (d n)) (h_alt : ℝ), 0 ≤ h_alt → ∀ (β : Fin (d n) → ℝ),
      β j = h_alt * Real.sqrt (σ n ^ 2 * (SigmaX n)⁻¹ j j / ((n : ℝ) - (d n : ℝ))) →
      let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
      let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
      let y := fun ω ↦ X ω *ᵥ β + ε ω
      (|(P n).real {ω | zα < olsTestStat (X ω) (y ω) j} -
          blockExchangeableLocalPower h_alt zα ρ r| ≤
        C * Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) := by
  obtain ⟨C₁, hC₁_pos, N₁, hN₁, hThm⟩ := power_approx_bound h zα
  set r_min := Finset.univ.inf' Finset.univ_nonempty r
  have hr_min_pos : 0 < r_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (hr_mem k).1
  let C_B : ℝ :=
    4 * (K : ℝ) / (blockConcConst * r_min) + 4 +
    ((max zα 0 + 1) * Real.sqrt (5 / 2 + 1 / (2 * blockConcConst))) *
      (Real.sqrt (K : ℝ) / (Real.sqrt π * c_min * r_min) +
        20 / (Real.sqrt (3 * π) * blockConcConst * Real.sqrt c_min * r_min))
  have hC_B_pos : 0 < C_B := by
    have hc6 := blockConcConst_pos
    have hc0 := hc_min.1
    positivity [le_max_right zα (0 : ℝ)]
  obtain ⟨N_exp, hN_exp⟩ :=
    eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max (Real.exp 2) ((4 / r_min) ^ 2))))
  let N : ℕ := max N₁ (max N_exp 3)
  let C : ℝ := C₁ * c_min ^ (-(3 / 2 : ℝ)) + C_B
  have hC_pos : 0 < C := by
    have hc0 := hc_min.1
    positivity
  refine ⟨C, hC_pos, N, le_trans hN₁ (le_max_left _ _), fun n _ hn j h_alt hh β hβj ↦ ?_⟩
  dsimp only
  have hn_n₀ : n₀ ≤ n := le_trans (le_trans hN₁ (le_max_left _ _)) hn
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp 2 ≤ (n : ℝ) := (le_max_left _ _).trans (hN_exp n (by omega))
  have hn_lb : (4 / r_min) ^ 2 ≤ (n : ℝ) := (le_max_right _ _).trans (hN_exp n (by omega))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge2 : 2 ≤ Real.log n := by
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 2) hn_pos).2 hn_exp
  have hlog_ge : 1 ≤ Real.log n := by linarith
  have hslog_ge : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.mpr hlog_ge
  have h_thm_bd := hThm n hn₁ j h_alt hh β hβj
  dsimp only at h_thm_bd
  have h_lam_ge : c_min ≤ (h.V_posDef n hn_n₀).isHermitian.minEigenvalue := by
    have hmin_eq :
        (h.V_posDef n hn_n₀).isHermitian.minEigenvalue =
        (isHermitian_blockDiagCorrMatrix_reindex (blk n) (hblk_sum n hn_n₀) ρ).minEigenvalue := by
      congr 1; exact hV n hn_n₀
    rw [hmin_eq]
    exact minEigenvalue_blockDiag_ge (blk n) (hblk_sum n hn_n₀) ρ hρ
  have h_lam_rpow :
      (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) ≤ c_min ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hc_min.1 h_lam_ge (by norm_num)
  have h_bd1 :
      |(P n).real {ω | zα < olsTestStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) j} -
        localPower h_alt zα (P n) (V n) (w n)| ≤
      (C₁ * c_min ^ (-(3 / 2 : ℝ))) * Real.sqrt (Real.log n) *
        max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    refine h_thm_bd.trans ?_
    calc
      C₁ * (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹
          ≤ C₁ * c_min ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
              Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by gcongr
      _ = (C₁ * c_min ^ (-(3 / 2 : ℝ))) * Real.sqrt (Real.log n) *
            max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by ring
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  have h_cpl := localPower_blockDiag_sub_le (blk n) (hblk_sum n hn_n₀) c_min hc_min ρ r hρ
    hr_mem hr_sum (hblk_diff n hn_n₀) (hw_law n hn_n₀) hn_exp hn_lb zα h_alt hh
  dsimp only at h_cpl
  rw [← hV n hn_n₀] at h_cpl
  have h_bd2 :
      |localPower h_alt zα (P n) (V n) (w n) - blockExchangeableLocalPower h_alt zα ρ r| ≤
      C_B * Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    refine h_cpl.trans ?_
    rw [div_eq_mul_inv]
    have h1 : Real.log n ≤ Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) := by
      calc
        Real.log n = 1 * Real.log n := (one_mul _).symm
        _ ≤ Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) :=
            mul_le_mul hslog_ge (le_max_right _ _) (by linarith) (Real.sqrt_nonneg _)
    calc
      C_B * Real.log n * (Real.sqrt n)⁻¹
          ≤ C_B * (Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n)) * (Real.sqrt n)⁻¹ := by
            gcongr
      _ = C_B * Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by ring
  have htri := abs_sub_le
    ((P n).real {ω | zα < olsTestStat (Z n ω * CFC.sqrt (SigmaX n))
      ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) j})
    (localPower h_alt zα (P n) (V n) (w n))
    (blockExchangeableLocalPower h_alt zα ρ r)
  refine (htri.trans (add_le_add h_bd1 h_bd2)).trans_eq ?_
  dsimp only [C]
  ring

/-- **Corollary 3.1** (`\label{corollary: power pihat_G(h,rho)}`,
`arXiv:2410.05567v1` lines 1013--1032): specialization of Corollary S.1 to $K = 1$ with
exchangeable correlation matrix $V_n = V_{1, \rho}$, yielding
$|\mathbb{P}(L_j^{-1}\widehat{\beta}_j > z_\alpha) - \pi(h, \rho)| \lesssim
\sqrt{\log n}\max(d_n, \log n) / \sqrt{n}$. -/
theorem exchangeable_power_approx
    {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    (hw_law : ∀ n, n₀ ≤ n → HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n))
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc 0 (1 - c_min))
    (hV : ∀ n, n₀ ≤ n → V n = exchangeableCorrMatrix n ρ₀)
    (zα : ℝ) :
    ∃ C > 0, ∃ N ≥ n₀, ∀ (n : ℕ) [NeZero n], N ≤ n →
        ∀ (j : Fin (d n)) (h_alt : ℝ), 0 ≤ h_alt → ∀ (β : Fin (d n) → ℝ),
      β j = h_alt * Real.sqrt (σ n ^ 2 * (SigmaX n)⁻¹ j j / ((n : ℝ) - (d n : ℝ))) →
      let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
      let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
      let y := fun ω ↦ X ω *ᵥ β + ε ω
      (|(P n).real {ω | zα < olsTestStat (X ω) (y ω) j} -
          exchangeableLocalPower h_alt zα ρ₀| ≤
        C * Real.sqrt (Real.log n) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) := by
  let blk : ℕ → Fin 1 → ℕ := fun n _ ↦ n
  have hblk_sum (n : ℕ) (_ : n₀ ≤ n) : ∑ k : Fin 1, blk n k = n := by simp [blk]
  have hblk_diff (n : ℕ) (hn : n₀ ≤ n) (k : Fin 1) :
      |(blk n k : ℝ) / n - (1 : ℝ)| ≤ 1 / Real.sqrt n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le h.n₀_pos hn)
    simp only [blk, div_self hn_pos.ne', sub_self, abs_zero]
    positivity
  have hV_bd (n : ℕ) (hn : n₀ ≤ n) :
      V n = (blockDiagCorrMatrix (blk n) (fun _ ↦ ρ₀)).reindex
        (finCongr (hblk_sum n hn)) (finCongr (hblk_sum n hn)) := by
    rw [hV n hn, ← blockDiagCorrMatrix_one_eq_exchangeable n ρ₀]
  obtain ⟨C, hC_pos, N, hN, h_main⟩ := blockDiag_exchangeable_power_approx h hw_law blk hblk_sum
    c_min hc_min (fun _ ↦ ρ₀) (fun _ ↦ hρ₀) (fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
    (by simp) hblk_diff hV_bd zα
  refine ⟨C, hC_pos, N, hN, fun n _ hn j h_alt hh β hβj ↦ ?_⟩
  simpa only [blockExchangeableLocalPower_one_eq_exchangeable] using h_main n hn j h_alt hh β hβj

/-- End-to-end correlated nonvacuity witness (`nonvacuity_*`) for **Theorem 3.1** and
**Corollary 3.1** (`\label{corollary: power pihat_G(h,rho)}`,
`ArxivVersionFinal.tex:L1013-1032`): instantiates `RegularityConditions` with genuinely correlated
equicorrelated Gaussian errors $V_n = V_{1, \rho_0} \neq I_n$ ($\rho_0 \in (0, 1 - c_{\min}]$) and
proves both the non-asymptotic power bound and convergence of the finite-sample test power to
`exchangeableLocalPower h_alt zα ρ₀`. -/
theorem nonvacuity_exchangeable_power_correlated
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioc 0 (1 - c_min))
    (zα h_alt : ℝ) (hh : 0 ≤ h_alt) :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin 1) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ),
      (∀ n, 1 ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions 2 (fun _ ↦ 1) P V (fun _ ↦ 1) Z w (fun _ ↦ 1) 2 2 1 1 ∧
      (∀ n, V n = exchangeableCorrMatrix n ρ₀) ∧
      (∀ n, 2 ≤ n → V n ≠ 1) ∧
      (∃ C > 0, ∃ N ≥ 2, ∀ (n : ℕ) [NeZero n], N ≤ n →
        let β : Fin 1 → ℝ := fun _ ↦ h_alt * Real.sqrt (1 / ((n : ℝ) - 1))
        |(P n).real {ω | zα < olsTestStat (Z n ω)
            (Z n ω *ᵥ β + CFC.sqrt (V n) *ᵥ w n ω) 0} -
          exchangeableLocalPower h_alt zα ρ₀| ≤
          C * Real.sqrt (Real.log n) * max (1 : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) ∧
      Tendsto (fun n : ℕ ↦
        let β : Fin 1 → ℝ := fun _ ↦ h_alt * Real.sqrt (1 / ((n : ℝ) - 1))
        (P n).real {ω | zα < olsTestStat (Z n ω)
          (Z n ω *ᵥ β + CFC.sqrt (V n) *ᵥ w n ω) 0})
        atTop (𝓝 (exchangeableLocalPower h_alt zα ρ₀)) := by
  have hρ₀_lt : ρ₀ < 1 := by linarith [hc_min.1, hρ₀.2]
  let V : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ exchangeableCorrMatrix n ρ₀
  have hV_pd (n : ℕ) (_ : 2 ≤ n) : (V n).PosDef :=
    exchangeableCorrMatrix_posDef hρ₀.1.le hρ₀_lt
  have hV_tr (n : ℕ) (_ : 2 ≤ n) : (V n).trace = (n : ℝ) :=
    exchangeableCorrMatrix_trace n ρ₀
  have hV_diag (n : ℕ) (_ : 2 ≤ n) (i : Fin n) : V n i i = 1 := by
    simp [V, exchangeableCorrMatrix_def]
  obtain ⟨Ω, mΩ, P, hP, Z, w, hnt, hreg, hw_law, _, _⟩ :=
    exists_unitDiag_regularityConditions_witness V hV_pd hV_tr hV_diag
  obtain ⟨C, hC_pos, N, hN, h_cor⟩ := exchangeable_power_approx hreg (fun n _ ↦ hw_law n)
    c_min hc_min ρ₀ ⟨hρ₀.1.le, hρ₀.2⟩ (fun _ _ ↦ rfl) zα
  have hbd (n : ℕ) [NeZero n] (hn : N ≤ n) :
      let β : Fin 1 → ℝ := fun _ ↦ h_alt * Real.sqrt (1 / ((n : ℝ) - 1))
      |(P n).real {ω | zα < olsTestStat (Z n ω)
          (Z n ω *ᵥ β + CFC.sqrt (V n) *ᵥ w n ω) 0} -
        exchangeableLocalPower h_alt zα ρ₀| ≤
        C * Real.sqrt (Real.log n) * max (1 : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    intro β
    have hstep := h_cor n hn 0 h_alt hh β (by simp [β])
    simpa only [CFC.sqrt_one, Matrix.mul_one, one_smul, Nat.cast_one] using hstep
  refine ⟨Ω, mΩ, P, hP, V, Z, w, hnt, hreg, fun _ ↦ rfl, ?_, ⟨C, hC_pos, N, hN, hbd⟩, ?_⟩
  · intro n hn h1
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i₀ i₁) h1
    simp only [V, exchangeableCorrMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, hi₀₁, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, mul_one,
      zero_add] at hentry
    exact hρ₀.1.ne' hentry
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_rate : Tendsto (fun n : ℕ ↦
        C * Real.sqrt (Real.log n) * max (1 : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt n) ^ 2 / Real.sqrt n) atTop (𝓝 0) :=
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).congr
          (f₂ := fun x : ℝ ↦ Real.log x ^ 2 / x) fun x ↦ by simp).comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hlim_sq : Tendsto (fun n : ℕ ↦ (4 * C) * (Real.log (Real.sqrt n) ^ 2 / Real.sqrt n))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hbase
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sq
        (Eventually.of_forall fun n ↦ by
          have : 0 ≤ max (1 : ℝ) (Real.log n) := le_max_of_le_left zero_le_one
          positivity) ?_
      filter_upwards [eventually_ge_atTop 3] with n hn3
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hlog_ge : 1 ≤ Real.log n := by
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have hexp_le : Real.exp 1 ≤ n := le_trans (by linarith [Real.exp_one_lt_d9]) h3
        simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).2 hexp_le
      have hsq_le : Real.sqrt (Real.log n) ≤ Real.log n :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hmax_eq : max (1 : ℝ) (Real.log n) = Real.log n := max_eq_right hlog_ge
      have hlog_eq : Real.log n = 2 * Real.log (Real.sqrt n) := by
        rw [Real.log_sqrt hn_pos.le]; ring
      rw [hmax_eq]
      calc
        C * Real.sqrt (Real.log n) * Real.log n * (Real.sqrt n)⁻¹
            ≤ C * Real.log n * Real.log n * (Real.sqrt n)⁻¹ := by gcongr
        _ = (4 * C) * (Real.log (Real.sqrt n) ^ 2 / Real.sqrt n) := by
              rw [hlog_eq, div_eq_mul_inv]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rate
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have : NeZero n := ⟨by omega⟩
    rw [Real.norm_eq_abs]
    exact hbd n (le_of_max_le_left hn)

/-- End-to-end two-block correlated nonvacuity witness (`nonvacuity_*`) for **Corollary S.1**
(`\label{eqn: power difference Gaussian and Diagonal V}`, `ArxivVersionFinal.tex:L3026-3043`):
instantiates `blockDiag_exchangeable_power_approx` with $K = 2$ genuinely distinct equicorrelated
blocks ($\rho_0 \neq \rho_1 \in (0, 1 - c_{\min}]$, asymptotic block proportions
$r = (1/2, 1/2)$, and finite-sample block sizes $(n / 2, n - n / 2)$). -/
theorem nonvacuity_blockDiag_exchangeable_power
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioc 0 (1 - c_min)) (hρ₁ : ρ₁ ∈ Set.Ioc 0 (1 - c_min))
    (zα h_alt : ℝ) (hh : 0 ≤ h_alt) :
    let blk : ℕ → Fin 2 → ℕ := fun n ↦ ![n / 2, n - n / 2]
    let ρ : Fin 2 → ℝ := ![ρ₀, ρ₁]
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∃ (hblk_sum : ∀ n : ℕ, ∑ k : Fin 2, blk n k = n)
      (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin 1) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ),
      (∀ n, 1 ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions 2 (fun _ ↦ 1) P V (fun _ ↦ 1) Z w (fun _ ↦ 1) 2 2 1 1 ∧
      (∀ n, V n = (blockDiagCorrMatrix (blk n) ρ).reindex
        (finCongr (hblk_sum n)) (finCongr (hblk_sum n))) ∧
      (∃ C > 0, ∃ N ≥ 2, ∀ (n : ℕ) [NeZero n], N ≤ n →
        let β : Fin 1 → ℝ := fun _ ↦ h_alt * Real.sqrt (1 / ((n : ℝ) - 1))
        |(P n).real {ω | zα < olsTestStat (Z n ω)
            (Z n ω *ᵥ β + CFC.sqrt (V n) *ᵥ w n ω) 0} -
          blockExchangeableLocalPower h_alt zα ρ r| ≤
          C * Real.sqrt (Real.log n) * max (1 : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) := by
  intro blk ρ r
  have hblk_sum (n : ℕ) : ∑ k : Fin 2, blk n k = n := by
    simp only [blk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hρ_mem (k : Fin 2) : ρ k ∈ Set.Icc 0 (1 - c_min) := by
    fin_cases k
    · exact ⟨hρ₀.1.le, hρ₀.2⟩
    · exact ⟨hρ₁.1.le, hρ₁.2⟩
  let V : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦
    (blockDiagCorrMatrix (blk n) ρ).reindex (finCongr (hblk_sum n)) (finCongr (hblk_sum n))
  have hV_pd (n : ℕ) (_ : 2 ≤ n) : (V n).PosDef :=
    posDef_blockDiagCorrMatrix_reindex (blk n) (hblk_sum n) hc_min.1 ρ hρ_mem
  have hV_diag (n : ℕ) (_ : 2 ≤ n) (i : Fin n) : V n i i = 1 := by
    simp [V, blockDiagCorrMatrix_def]
  have hV_tr (n : ℕ) (hn : 2 ≤ n) : (V n).trace = (n : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, hV_diag n hn, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨Ω, mΩ, P, hP, Z, w, hnt, hreg, hw_law, _, _⟩ :=
    exists_unitDiag_regularityConditions_witness V hV_pd hV_tr hV_diag
  have hr_mem (k : Fin 2) : r k ∈ Set.Ioc 0 1 := by
    fin_cases k <;> exact ⟨by norm_num [r], by norm_num [r]⟩
  have hr_sum : ∑ k : Fin 2, r k = 1 := by
    simp [r, Fin.sum_univ_two]; norm_num
  have hblk_diff (n : ℕ) (hn : 2 ≤ n) (k : Fin 2) :
      |(blk n k : ℝ) / n - r k| ≤ 1 / Real.sqrt n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsn_le : Real.sqrt n ≤ 2 * (n : ℝ) := by
      have h1 : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith⟩
      linarith
    have hdiv_le : 1 / (2 * (n : ℝ)) ≤ 1 / Real.sqrt n :=
      one_div_le_one_div_of_le hsn_pos hsn_le
    have hmod := Nat.div_add_mod n 2
    have hrem : n % 2 ≤ 1 := by omega
    have h2q_lo : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have h2q_hi : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    have h0_abs : |((n / 2 : ℕ) : ℝ) / n - 1 / 2| ≤ 1 / (2 * (n : ℝ)) := by
      rw [show ((n / 2 : ℕ) : ℝ) / n - 1 / 2 = (2 * ((n / 2 : ℕ) : ℝ) - n) / (2 * n) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    fin_cases k
    · change |((n / 2 : ℕ) : ℝ) / n - 1 / 2| ≤ 1 / Real.sqrt n
      exact h0_abs.trans hdiv_le
    · have hsub_cast : ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) :=
        Nat.cast_sub (Nat.div_le_self n 2)
      have h1_eq : |((n - n / 2 : ℕ) : ℝ) / n - 1 / 2| = |((n / 2 : ℕ) : ℝ) / n - 1 / 2| := by
        rw [hsub_cast, show ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) / n - 1 / 2 =
          -(((n / 2 : ℕ) : ℝ) / n - 1 / 2) by field_simp [hn_pos.ne']; ring, abs_neg]
      change |((n - n / 2 : ℕ) : ℝ) / n - 1 / 2| ≤ 1 / Real.sqrt n
      rw [h1_eq]
      exact h0_abs.trans hdiv_le
  obtain ⟨C, hC_pos, N, hN, h_main⟩ := blockDiag_exchangeable_power_approx hreg
    (fun n _ ↦ hw_law n) blk (fun n _ ↦ hblk_sum n) c_min hc_min ρ hρ_mem r hr_mem hr_sum
    hblk_diff (fun _ _ ↦ rfl) zα
  refine ⟨hblk_sum, Ω, mΩ, P, hP, V, Z, w, hnt, hreg, fun _ ↦ rfl, C, hC_pos, N, hN,
    fun n _ hn ↦ ?_⟩
  intro β
  have hstep := h_main n hn 0 h_alt hh β (by simp [β])
  simpa only [CFC.sqrt_one, Matrix.mul_one, one_smul, Nat.cast_one] using hstep

end BlockPowerCoupling

end Papers.arxiv_2410_05567
