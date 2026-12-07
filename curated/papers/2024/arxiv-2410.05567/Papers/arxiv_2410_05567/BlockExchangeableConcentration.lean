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

public import Papers.arxiv_2410_05567.LinearRegression
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Concentration.SubGamma
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Block-Diagonal Concentration and Moment Bounds (Lemmas S.15--S.17)

Formalizes the block-diagonal Gaussian residual matrix concentration, expectation discrepancy
bounds, and weighted $\chi_1^2$ tail estimates from
`ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):

## Main declarations

- `blockConcConst`, `blockDiagResidualMatrix`, `blockSubMeanZ`, `blockSubSumSq`: exponential rate
  $\widetilde{c}_6 = 1/96$, residual block matrix $\Lambda' = \mathrm{diag}\{(1-\rho_k) I_{n_k}\}$,
  block-normalized Gaussian projections $Z_k$, and block sums of squares $S_k$.
- `prob_blockDiagResidual_abs_sub_gt_le`: **Lemma S.15**.
- `expectation_blockExchangeable_approx_terms`: **Lemma S.16**.
- `prob_sum_weighted_sq_sub_gt_le`, `prob_blockWeight_chiSq_sub_gt_le`: **Lemma S.17**.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixBEC {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Constants, Block Quadratic Decomposition, and Gaussian / Chi-Squared Laws -/

section BlockAlgebra

/-- Sub-gamma exponential rate constant $\widetilde{c}_6 = 1 / 96 \in (0, 1)$ used in
Lemmas S.15--S.17 and Corollary S.1. -/
noncomputable def blockConcConst : ℝ := 1 / 96

lemma blockConcConst_def : blockConcConst = 1 / 96 := rfl

lemma blockConcConst_pos : 0 < blockConcConst := by norm_num [blockConcConst]

lemma blockConcConst_lt_one : blockConcConst < 1 := by norm_num [blockConcConst]

/-- Residual diagonal matrix
$\Lambda' = \mathrm{diag}\{(1 - \rho_1) I_{n_1}, \dots, (1 - \rho_K) I_{n_K}\}$
for block sizes `blk : Fin K → ℕ`. -/
noncomputable def blockDiagResidualMatrix {K : ℕ} (blk : Fin K → ℕ)
    (ρ : Fin K → ℝ) : Matrix (Fin (∑ k : Fin K, blk k)) (Fin (∑ k : Fin K, blk k)) ℝ :=
  Matrix.diagonal fun i ↦ 1 - ρ (finSigmaFinEquiv.symm i).1

lemma blockDiagResidualMatrix_def {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ) :
    blockDiagResidualMatrix blk ρ =
      Matrix.diagonal fun i ↦ 1 - ρ (finSigmaFinEquiv.symm i).1 := rfl

/-- Standardized block mean $Z_k = n_k^{-1/2} \sum_{i=1}^{n_k} w_{k,i}$ on block $k$. -/
noncomputable def blockSubMeanZ {K : ℕ} (blk : Fin K → ℕ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) (k : Fin K) : ℝ :=
  (Real.sqrt (blk k))⁻¹ * ∑ i : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, i⟩)

lemma blockSubMeanZ_def {K : ℕ} (blk : Fin K → ℕ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) (k : Fin K) :
    blockSubMeanZ blk w₀ k =
      (Real.sqrt (blk k))⁻¹ * ∑ i : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, i⟩) := rfl

/-- Within-block sum of squares $S_k = \sum_{i=1}^{n_k} w_{k,i}^2$ on block $k$. -/
noncomputable def blockSubSumSq {K : ℕ} (blk : Fin K → ℕ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) (k : Fin K) : ℝ :=
  ∑ i : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, i⟩) ^ 2

lemma blockSubSumSq_def {K : ℕ} (blk : Fin K → ℕ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) (k : Fin K) :
    blockSubSumSq blk w₀ k = ∑ i : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, i⟩) ^ 2 := rfl

lemma dotProduct_reindex_mulVec {m n : ℕ} (e : Fin m ≃ Fin n) (M : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (M.reindex e e *ᵥ x) = (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv e (fun i ↦ x (e i) * ∑ j : Fin m, M i j * x (e j))
    (fun i' ↦ x i' * ∑ j' : Fin n, M (e.symm i') (e.symm j') * x j') fun i ↦ by
      congr 1; exact Fintype.sum_equiv e _ _ fun j ↦ by simp]
  rfl

lemma sum_blockSubSumSq_eq_dotProduct {K : ℕ} (blk : Fin K → ℕ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) :
    ∑ k : Fin K, blockSubSumSq blk w₀ k = w₀ ⬝ᵥ w₀ := by
  have h2 : w₀ ⬝ᵥ w₀ = ∑ i : Fin (∑ k : Fin K, blk k), w₀ i ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have h1 : w₀ ⬝ᵥ w₀ = ∑ p : Σ k : Fin K, Fin (blk k), w₀ (finSigmaFinEquiv p) ^ 2 := by
    rw [h2]
    exact (Fintype.sum_equiv finSigmaFinEquiv (fun p ↦ w₀ (finSigmaFinEquiv p) ^ 2)
      (fun i ↦ w₀ i ^ 2) fun _ ↦ rfl).symm
  rw [h1, Fintype.sum_sigma]
  rfl

lemma dotProduct_blockDiagResidualMatrix_mulVec {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) :
    w₀ ⬝ᵥ (blockDiagResidualMatrix blk ρ *ᵥ w₀) =
      ∑ k : Fin K, (1 - ρ k) * blockSubSumSq blk w₀ k := by
  have h1 : w₀ ⬝ᵥ (blockDiagResidualMatrix blk ρ *ᵥ w₀) =
      ∑ i : Fin (∑ k : Fin K, blk k), (1 - ρ (finSigmaFinEquiv.symm i).1) * w₀ i ^ 2 := by
    simp only [blockDiagResidualMatrix_def, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 :
      (∑ i : Fin (∑ k : Fin K, blk k), (1 - ρ (finSigmaFinEquiv.symm i).1) * w₀ i ^ 2) =
      ∑ p : Σ k : Fin K, Fin (blk k), (1 - ρ p.1) * w₀ (finSigmaFinEquiv p) ^ 2 :=
    (Fintype.sum_equiv finSigmaFinEquiv
      (fun p : Σ k : Fin K, Fin (blk k) ↦ (1 - ρ p.1) * w₀ (finSigmaFinEquiv p) ^ 2)
      (fun i ↦ (1 - ρ (finSigmaFinEquiv.symm i).1) * w₀ i ^ 2) fun p ↦ by simp).symm
  rw [h1, h2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [blockSubSumSq_def, Finset.mul_sum]

lemma dotProduct_blockDiagCorrMatrix_mulVec {K : ℕ} (blk : Fin K → ℕ) (ρ : Fin K → ℝ)
    (w₀ : Fin (∑ k : Fin K, blk k) → ℝ) :
    w₀ ⬝ᵥ (blockDiagCorrMatrix blk ρ *ᵥ w₀) =
      ∑ k : Fin K, (blk k : ℝ) * ρ k * blockSubMeanZ blk w₀ k ^ 2 +
        w₀ ⬝ᵥ (blockDiagResidualMatrix blk ρ *ᵥ w₀) := by
  have h_entry (i j : Fin (∑ k : Fin K, blk k)) :
      blockDiagCorrMatrix blk ρ i j =
        (if i = j then 1 - ρ (finSigmaFinEquiv.symm i).1 else 0) +
          (if (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
            then ρ (finSigmaFinEquiv.symm i).1 else 0) := by
    simp only [blockDiagCorrMatrix_def]
    by_cases hp : (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
    · by_cases hij : i = j
      · simp [hij]
      · simp [hp, hij]
    · have hij : i ≠ j := fun h ↦ hp (by subst h; rfl)
      simp [hp, hij]
  have hsplit : w₀ ⬝ᵥ (blockDiagCorrMatrix blk ρ *ᵥ w₀) =
      (∑ i, ∑ j, w₀ i * ((if i = j then 1 - ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j)) +
      (∑ i, ∑ j, w₀ i * ((if (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
        then ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j)) := by
    rw [← Finset.sum_add_distrib]
    change ∑ i, w₀ i * (blockDiagCorrMatrix blk ρ *ᵥ w₀) i = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    change w₀ i * (∑ j, blockDiagCorrMatrix blk ρ i j * w₀ j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h_entry i j]; ring
  have hterm2 :
      (∑ i, ∑ j, w₀ i * ((if i = j then 1 - ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j)) =
      w₀ ⬝ᵥ (blockDiagResidualMatrix blk ρ *ᵥ w₀) := by
    simp only [blockDiagResidualMatrix_def, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_ite_eq]
  have hterm1 :
      (∑ i : Fin (∑ k : Fin K, blk k), ∑ j : Fin (∑ k : Fin K, blk k),
        w₀ i * ((if (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
          then ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j)) =
      ∑ k : Fin K, (blk k : ℝ) * ρ k * blockSubMeanZ blk w₀ k ^ 2 := by
    let F : (Σ k : Fin K, Fin (blk k)) → (Σ k : Fin K, Fin (blk k)) → ℝ :=
      fun p q ↦
        w₀ (finSigmaFinEquiv p) * ((if p.1 = q.1 then ρ p.1 else 0) * w₀ (finSigmaFinEquiv q))
    have houter :
        (∑ i : Fin (∑ k : Fin K, blk k), ∑ j : Fin (∑ k : Fin K, blk k),
          w₀ i * ((if (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
            then ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j)) =
        ∑ p : Σ k : Fin K, Fin (blk k), ∑ q : Σ k : Fin K, Fin (blk k), F p q :=
      (Fintype.sum_equiv finSigmaFinEquiv (fun p ↦ ∑ q, F p q)
        (fun i ↦ ∑ j, w₀ i * ((if (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm j).1
          then ρ (finSigmaFinEquiv.symm i).1 else 0) * w₀ j))
        fun p ↦ Fintype.sum_equiv finSigmaFinEquiv (fun q ↦ F p q) _
          (fun q ↦ by simp [F])).symm
    rw [houter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner (a : Fin (blk k)) :
        (∑ q : Σ k' : Fin K, Fin (blk k'), F ⟨k, a⟩ q) =
          ∑ b : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, a⟩) *
            (ρ k * w₀ (finSigmaFinEquiv ⟨k, b⟩)) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun b _ ↦ by simp [F, Ne.symm hk'])
        (fun hk ↦ by simp at hk)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [F]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
    have halg : (∑ a : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, a⟩) *
        ∑ b : Fin (blk k), ρ k * w₀ (finSigmaFinEquiv ⟨k, b⟩)) =
        ρ k * (∑ a : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, a⟩)) ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have halg' : (∑ a : Fin (blk k), ∑ b : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, a⟩) *
        (ρ k * w₀ (finSigmaFinEquiv ⟨k, b⟩))) =
        ρ k * (∑ a : Fin (blk k), w₀ (finSigmaFinEquiv ⟨k, a⟩)) ^ 2 := by
      rw [← halg]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    rw [halg', blockSubMeanZ_def, mul_pow]
    rcases Nat.eq_zero_or_pos (blk k) with hk0 | hk_pos
    · simp [hk0, Finset.sum_empty]
    · have hkR : (0 : ℝ) < blk k := Nat.cast_pos.mpr hk_pos
      rw [inv_pow, Real.sq_sqrt hkR.le]
      field_simp [hkR.ne']
  rw [hsplit, hterm1, hterm2, add_comm]

lemma hasLaw_comp_finCongr {m n : ℕ} (hmn : m = n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : Ω → Fin n → ℝ}
    (hw : HasLaw w (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ w ω ∘ finCongr hmn)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) P := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (finCongr hmn)).symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) (finCongr hmn)).symm
  have hcomp : (fun ω ↦ w ω ∘ finCongr hmn) = e ∘ w := by
    ext ω i
    simp [e, MeasurableEquiv.piCongrLeft]
  rw [hcomp]
  refine ⟨e.measurable.comp_aemeasurable hw.aemeasurable, ?_⟩
  change P.map (e ∘ w) = _
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hw.aemeasurable,
    hw.map_eq, hmp.map_eq]

lemma measurable_blockSubMeanZ {K : ℕ} (blk : Fin K → ℕ) :
    Measurable (blockSubMeanZ blk) := by
  refine Measurable.of_eval fun k ↦ ?_
  simp only [blockSubMeanZ_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply _)

lemma measurable_blockSubSumSq {K : ℕ} (blk : Fin K → ℕ) (k : Fin K) :
    Measurable (fun w₀ : Fin (∑ j : Fin K, blk j) → ℝ ↦ blockSubSumSq blk w₀ k) := by
  simp only [blockSubSumSq_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply _).pow_const 2

lemma hasLaw_blockSubMeanZ_pi_gaussianReal {K : ℕ} (blk : Fin K → ℕ)
    (hblk : ∀ k : Fin K, 1 ≤ blk k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w' : Ω → Fin (∑ k : Fin K, blk k) → ℝ}
    (hw' : HasLaw w' (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ blockSubMeanZ blk (w' ω))
      (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P := by
  let N := ∑ k : Fin K, blk k
  let L : Matrix (Fin K) (Fin N) ℝ := Matrix.of fun k i ↦
    if (finSigmaFinEquiv.symm i).1 = k then (Real.sqrt (blk k))⁻¹ else 0
  have hL_eval (w₀ : Fin N → ℝ) :
      (L.toEuclideanLin (WithLp.toLp 2 w₀)).ofLp = blockSubMeanZ blk w₀ := by
    ext k
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, blockSubMeanZ_def]
    have hsum :
        (∑ x : Fin N, (if (finSigmaFinEquiv.symm x).1 = k then (Real.sqrt (blk k))⁻¹ else 0) *
          w₀ x) =
        ∑ p : Σ m : Fin K, Fin (blk m),
          (if p.1 = k then (Real.sqrt (blk k))⁻¹ else 0) * w₀ (finSigmaFinEquiv p) :=
      (Fintype.sum_equiv finSigmaFinEquiv
        (fun p : Σ m : Fin K, Fin (blk m) ↦
          (if p.1 = k then (Real.sqrt (blk k))⁻¹ else 0) * w₀ (finSigmaFinEquiv p))
        (fun x : Fin N ↦
          (if (finSigmaFinEquiv.symm x).1 = k then (Real.sqrt (blk k))⁻¹ else 0) * w₀ x)
        fun p ↦ by simp).symm
    rw [hsum, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun hk ↦ by simp at hk)]
    simp [Finset.mul_sum]
  have hLLt : L * (1 : Matrix (Fin N) (Fin N) ℝ) * Lᵀ = 1 := by
    rw [Matrix.mul_one]
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, Matrix.one_apply]
    have hsum :
        (∑ x : Fin N,
          (if (finSigmaFinEquiv.symm x).1 = k₁ then (Real.sqrt (blk k₁))⁻¹ else 0) *
            (if (finSigmaFinEquiv.symm x).1 = k₂ then (Real.sqrt (blk k₂))⁻¹ else 0)) =
        ∑ p : Σ m : Fin K, Fin (blk m),
          (if p.1 = k₁ then (Real.sqrt (blk k₁))⁻¹ else 0) *
            (if p.1 = k₂ then (Real.sqrt (blk k₂))⁻¹ else 0) :=
      (Fintype.sum_equiv finSigmaFinEquiv
        (fun p : Σ m : Fin K, Fin (blk m) ↦
          (if p.1 = k₁ then (Real.sqrt (blk k₁))⁻¹ else 0) *
            (if p.1 = k₂ then (Real.sqrt (blk k₂))⁻¹ else 0))
        (fun x : Fin N ↦
          (if (finSigmaFinEquiv.symm x).1 = k₁ then (Real.sqrt (blk k₁))⁻¹ else 0) *
            (if (finSigmaFinEquiv.symm x).1 = k₂ then (Real.sqrt (blk k₂))⁻¹ else 0))
        fun p ↦ by simp).symm
    rw [hsum, Fintype.sum_sigma]
    by_cases h12 : k₁ = k₂
    · subst h12
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k₁ (fun m _ hm ↦ by simp [hm]) (fun hk ↦ by simp at hk)]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk1_pos : (0 : ℝ) < blk k₁ := Nat.cast_pos.mpr (hblk k₁)
      rw [← mul_inv, Real.mul_self_sqrt hk1_pos.le, mul_inv_cancel₀ hk1_pos.ne']
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hm1 : m = k₁ <;> simp [hm1, h12]
  have h_wLp : HasLaw (fun ω ↦ WithLp.toLp 2 (w' ω)) (multivariateGaussian 0 1) P := by
    refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hw'.aemeasurable, ?_⟩
    change P.map ((WithLp.toLp 2) ∘ w') = _
    rw [← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable
        hw'.aemeasurable, hw'.map_eq,
      TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin N))]
    simp only [PiLp.zero_apply]
    rfl
  have h_aff : HasLaw (fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 (w' ω)))
      (multivariateGaussian 0 1) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin N)) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ (Fin K))
    simp only [map_zero, add_zero, hLLt] at hmap
    refine ⟨L.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp_aemeasurable
        h_wLp.aemeasurable, ?_⟩
    change P.map (L.toEuclideanLin ∘ fun ω ↦ WithLp.toLp 2 (w' ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
        L.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
        h_wLp.aemeasurable, h_wLp.map_eq, hmap]
  refine ⟨(measurable_blockSubMeanZ blk).comp_aemeasurable hw'.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ blockSubMeanZ blk (w' ω)) =
      WithLp.ofLp ∘ fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 (w' ω)) := by
    ext ω k
    exact (congrFun (hL_eval (w' ω)) k).symm
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable.aemeasurable h_aff.aemeasurable,
    h_aff.map_eq,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin K)),
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  simp only [PiLp.zero_apply]
  rw [show (WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K))) = id from rfl,
    Measure.map_id]

lemma iIndepFun_eval_of_hasLaw_pi_gaussian {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    (hX : HasLaw X (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) :
    iIndepFun (fun i ω ↦ X ω i) P ∧ ∀ i : ι, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P := by
  have h_marg (i : ι) : HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P := by
    refine ⟨(measurable_pi_apply i).comp_aemeasurable hX.aemeasurable, ?_⟩
    change P.map (Function.eval i ∘ X) = gaussianReal 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX.aemeasurable,
      hX.map_eq, (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).map_eq]
  refine ⟨?_, h_marg⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h_marg i).aemeasurable]
  simp_rw [(h_marg _).map_eq]
  exact hX.map_eq

lemma hasLaw_blockSubSumSq_chiSquared {K : ℕ} (blk : Fin K → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w' : Ω → Fin (∑ k : Fin K, blk k) → ℝ}
    (hw' : HasLaw w' (Measure.pi fun _ ↦ gaussianReal 0 1) P) (k : Fin K) :
    HasLaw (fun ω ↦ blockSubSumSq blk (w' ω) k)
      (TauCeti.Probability.chiSquaredMeasure (blk k)) P := by
  obtain ⟨hind_w', hmarg_w'⟩ := iIndepFun_eval_of_hasLaw_pi_gaussian hw'
  let g : Fin (blk k) → Fin (∑ j : Fin K, blk j) := fun i ↦ finSigmaFinEquiv ⟨k, i⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have := finSigmaFinEquiv.injective hab
    exact eq_of_heq (Sigma.ext_iff.mp this).2
  have hind_k : iIndepFun (fun (i : Fin (blk k)) ω ↦ w' ω (g i)) P := hind_w'.precomp hg_inj
  simpa only [blockSubSumSq_def, g, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_k fun i ↦ hmarg_w' (g i)

end BlockAlgebra

/-! ### 2. Lemma S.15: Concentration of $\mathbf{w}^\top \Lambda' \mathbf{w} / n$ -/

section LemmaS15

/-- **Lemma S.15** (`\label{lemma: power pihat_G(h, vecrho, vecr) Concentration}`,
`arXiv:2410.05567v1` lines 1917--1974): for Gaussian $w \sim \mathcal{N}(0, I_n)$ and block
residual matrix $\Lambda' = \mathrm{diag}\{(1 - \rho_k) I_{n_k}\}$ with $|n_k / n - r_k| \le
1 / \sqrt{n}$ and $n \ge (4 / \min_k r_k)^2$,
$$
\mathbb{P}\!\left( \left| \frac{w^\top \Lambda' w}{n} - \sum_{k=1}^K r_k (1 - \rho_k) \right|
> \frac{1}{2} \sum_{k=1}^K r_k (1 - \rho_k) \right)
\le 2 K \exp\!\left( -\widetilde{c}_6 (\min_{1 \le k \le K} r_k) n \right).
$$ -/
theorem prob_blockDiagResidual_abs_sub_gt_le {K n : ℕ} [NeZero K] (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) (ρ r : Fin K → ℝ)
    (hρ : ∀ k : Fin K, ρ k ∈ Set.Ico 0 1) (hr_mem : ∀ k : Fin K, r k ∈ Set.Ioc 0 1)
    (hblk_diff : ∀ k : Fin K, |(blk k : ℝ) / n - r k| ≤ 1 / Real.sqrt n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → Fin n → ℝ} (hw_law : HasLaw w (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P)
    (hn_lb : (4 / Finset.univ.inf' Finset.univ_nonempty r) ^ 2 ≤ (n : ℝ)) :
    let e := finCongr hblk_sum
    let lamRes := (blockDiagResidualMatrix blk ρ).reindex e e
    let r_min := Finset.univ.inf' Finset.univ_nonempty r
    P.real {ω | (1 / 2 : ℝ) * ∑ k : Fin K, r k * (1 - ρ k) <
        |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)|} ≤
      2 * (K : ℝ) * Real.exp (-blockConcConst * r_min * n) := by
  dsimp only
  set r_min := Finset.univ.inf' Finset.univ_nonempty r
  have hr_pos (k : Fin K) : 0 < r k := (hr_mem k).1
  have hr_le (k : Fin K) : r k ≤ 1 := (hr_mem k).2
  have hr_min_le (k : Fin K) : r_min ≤ r k := Finset.inf'_le r (Finset.mem_univ k)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_pos k
  have hr_min_le_one : r_min ≤ 1 := (hr_min_le 0).trans (hr_le 0)
  have hn_ge16 : (16 : ℝ) ≤ n := by
    have h4 : (4 : ℝ) ≤ 4 / r_min := by
      rw [le_div_iff₀ hr_min_pos]; nlinarith
    exact (by norm_num : (16 : ℝ) = 4 ^ 2).trans_le
      ((pow_le_pow_left₀ zero_le_four h4 2).trans hn_lb)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_sn : 1 / Real.sqrt n ≤ r_min / 4 := by
    have h1 : 4 / r_min ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn_lb
    rw [div_le_div_iff₀ hsn_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := (div_le_iff₀ hr_min_pos).mp h1
    linarith
  let e := finCongr hblk_sum
  let lamRes := (blockDiagResidualMatrix blk ρ).reindex e e
  let w' : Ω → Fin (∑ k : Fin K, blk k) → ℝ := fun ω ↦ w ω ∘ e
  have hw'_law : HasLaw w' (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    hasLaw_comp_finCongr hblk_sum hw_law
  have hquad (ω : Ω) :
      w ω ⬝ᵥ (lamRes *ᵥ w ω) = ∑ k : Fin K, (1 - ρ k) * blockSubSumSq blk (w' ω) k := by
    rw [dotProduct_reindex_mulVec e (blockDiagResidualMatrix blk ρ) (w ω)]
    exact dotProduct_blockDiagResidualMatrix_mulVec blk ρ (w' ω)
  have hsub :
      {ω | (1 / 2 : ℝ) * ∑ k : Fin K, r k * (1 - ρ k) <
          |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)|} ⊆
      ⋃ k : Fin K, {ω | (n : ℝ) * r k / 4 ≤ |blockSubSumSq blk (w' ω) k - (blk k : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    rw [hquad ω] at hω
    have hsum_gt : (1 / 2 : ℝ) * n * ∑ k : Fin K, r k * (1 - ρ k) <
        |∑ k : Fin K, (1 - ρ k) * (blockSubSumSq blk (w' ω) k - (n : ℝ) * r k)| := by
      have hrew : (∑ k : Fin K, (1 - ρ k) * blockSubSumSq blk (w' ω) k) / n -
          ∑ k : Fin K, r k * (1 - ρ k) =
          (∑ k : Fin K, (1 - ρ k) * (blockSubSumSq blk (w' ω) k - (n : ℝ) * r k)) / n := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hn_pos.ne']
      rw [hrew, abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos] at hω
      linarith
    have htri : |∑ k : Fin K, (1 - ρ k) * (blockSubSumSq blk (w' ω) k - (n : ℝ) * r k)| ≤
        ∑ k : Fin K, (1 - ρ k) * |blockSubSumSq blk (w' ω) k - (n : ℝ) * r k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hρ k).2.le)]
    have hdiff : ∑ k : Fin K, (1 / 2 : ℝ) * n * r k * (1 - ρ k) <
        ∑ k : Fin K, (1 - ρ k) * |blockSubSumSq blk (w' ω) k - (n : ℝ) * r k| := by
      have hfac : (1 / 2 : ℝ) * n * ∑ k : Fin K, r k * (1 - ρ k) =
          ∑ k : Fin K, (1 / 2 : ℝ) * n * r k * (1 - ρ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    by_contra hnone
    push Not at hnone
    have hsum_le :
        ∑ k : Fin K, (1 - ρ k) * |blockSubSumSq blk (w' ω) k - (n : ℝ) * r k| ≤
        ∑ k : Fin K, (1 / 2 : ℝ) * n * r k * (1 - ρ k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_diff : |(blk k : ℝ) - n * r k| ≤ n * r k / 4 := by
        have hd := hblk_diff k
        have hrew : (blk k : ℝ) / n - r k = ((blk k : ℝ) - n * r k) / n := by
          field_simp [hn_pos.ne']
        rw [hrew, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos] at hd
        have hr_4 : 1 / Real.sqrt n * (n : ℝ) ≤ n * r k / 4 := by
          have hle : 1 / Real.sqrt n ≤ r k / 4 := by linarith [hinv_sn, hr_min_le k]
          nlinarith [hn_pos]
        linarith
      have hk_lt := hnone k
      have h_abs_rk : |blockSubSumSq blk (w' ω) k - n * r k| < (1 / 2 : ℝ) * n * r k := by
        have htri_k : |blockSubSumSq blk (w' ω) k - n * r k| ≤
            |blockSubSumSq blk (w' ω) k - blk k| + |(blk k : ℝ) - n * r k| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (blockSubSumSq blk (w' ω) k - blk k) ((blk k : ℝ) - n * r k)
        linarith
      have h1ρ_nn : 0 ≤ 1 - ρ k := sub_nonneg.mpr (hρ k).2.le
      calc
        (1 - ρ k) * |blockSubSumSq blk (w' ω) k - n * r k|
            ≤ (1 - ρ k) * ((1 / 2 : ℝ) * n * r k) :=
              mul_le_mul_of_nonneg_left h_abs_rk.le h1ρ_nn
        _ = (1 / 2 : ℝ) * n * r k * (1 - ρ k) := by ring
    linarith
  have hterm (k : Fin K) :
      P.real {ω | (n : ℝ) * r k / 4 ≤ |blockSubSumSq blk (w' ω) k - (blk k : ℝ)|} ≤
        2 * Real.exp (-blockConcConst * r_min * n) := by
    have hlaw_k := hasLaw_blockSubSumSq_chiSquared blk hw'_law k
    have hsg0 : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - ((blk k : ℝ≥0) : ℝ))
        (2 * (blk k : ℝ≥0)) 2 (P.map fun ω ↦ blockSubSumSq blk (w' ω) k) := by
      rw [hlaw_k.map_eq]
      exact hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (blk k)
    have hsg : HasTwoSidedSubGammaMGF
        (fun ω ↦ blockSubSumSq blk (w' ω) k - (blk k : ℝ))
        (2 * (blk k : ℝ≥0)) 2 P :=
      (hsg0.of_map hlaw_k.aemeasurable).congr (Eventually.of_forall fun _ ↦ by simp)
    have ht_nn : 0 ≤ (n : ℝ) * r k / 4 := by positivity [hr_pos k]
    have htail := hsg.measureReal_abs_ge_le ht_nn
    have hblk_le : (blk k : ℝ) ≤ (5 / 4 : ℝ) * n * r k := by
      have hd := (le_abs_self _).trans (hblk_diff k)
      have hle : (blk k : ℝ) / n ≤ r k + r k / 4 := by
        linarith [hinv_sn, show r_min / 4 ≤ r k / 4 by linarith [hr_min_le k]]
      calc
        (blk k : ℝ) = ((blk k : ℝ) / n) * n := (div_mul_cancel₀ _ hn_pos.ne').symm
        _ ≤ (r k + r k / 4) * n := mul_le_mul_of_nonneg_right hle hn_pos.le
        _ = (5 / 4 : ℝ) * n * r k := by ring
    have hden_le : 2 * (((2 * (blk k : ℝ≥0) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * ((n : ℝ) * r k / 4)) ≤
        6 * (n * r k) := by
      push_cast
      linarith
    have hden_pos : 0 < 2 * (((2 * (blk k : ℝ≥0) : ℝ≥0) : ℝ) +
        ((2 : ℝ≥0) : ℝ) * ((n : ℝ) * r k / 4)) := by
      have h2n : 0 < (n : ℝ) * r k / 4 := mul_pos (mul_pos hn_pos (hr_pos k)) (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (blk k)]
    have hrate : blockConcConst * r_min * n ≤
        ((n : ℝ) * r k / 4) ^ 2 /
          (2 * (((2 * (blk k : ℝ≥0) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * ((n : ℝ) * r k / 4))) := by
      have hstep : ((n : ℝ) * r k / 4) ^ 2 / (6 * (n * r k)) ≤
          ((n : ℝ) * r k / 4) ^ 2 /
            (2 * (((2 * (blk k : ℝ≥0) : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * ((n : ℝ) * r k / 4))) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
      have hsimp : ((n : ℝ) * r k / 4) ^ 2 / (6 * (n * r k)) = blockConcConst * r k * n := by
        rw [blockConcConst_def]
        field_simp [hn_pos.ne', (hr_pos k).ne']
        ring
      have hmin_le : blockConcConst * r_min * n ≤ blockConcConst * r k * n := by
        have hc6 := blockConcConst_pos.le
        have hrm := hr_min_le k
        nlinarith [mul_nonneg hc6 hn_pos.le]
      linarith
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [neg_div]
    linarith
  have hm := (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_iUnion_fintype_le (μ := P)
      (fun k : Fin K ↦ {ω | (n : ℝ) * r k / 4 ≤ |blockSubSumSq blk (w' ω) k - (blk k : ℝ)|}))
  calc
    P.real {ω | (1 / 2 : ℝ) * ∑ k : Fin K, r k * (1 - ρ k) <
        |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)|}
        ≤ ∑ k : Fin K,
            P.real {ω | (n : ℝ) * r k / 4 ≤ |blockSubSumSq blk (w' ω) k - (blk k : ℝ)|} := hm
    _ ≤ ∑ _k : Fin K, (2 * Real.exp (-blockConcConst * r_min * n)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * (K : ℝ) * Real.exp (-blockConcConst * r_min * n) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

end LemmaS15

/-! ### 3. Lemma S.16: Expectation Bounds for Block-Diagonal Discrepancy -/

section LemmaS16

private lemma l2_abs_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m : ℝ} (hX : MemLp X 2 P) (hm : ∫ ω, X ω ∂P = m)
    (hvar : Var[X; P] = 2 * m) :
    ∫ ω, |X ω - m| ∂P ≤ Real.sqrt (2 * m) := by
  have hm_sub : MemLp (fun ω ↦ X ω - m) 2 P := hX.sub (memLp_const m)
  have hm_abs : MemLp (fun ω ↦ |X ω - m|) 2 P := hm_sub.abs
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun ω ↦ abs_nonneg (X ω - m))
    (by simpa using memLp_const (1 : ℝ)) (by simpa using hm_abs)
  have h1_int : (∫ _ω : Ω, (1 : ℝ) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = 1 := by
    simp
  have h2_eq : ∫ ω, |X ω - m| ^ (2 : ℝ) ∂P = 2 * m := by
    have hv := ProbabilityTheory.variance_eq_integral hX.aemeasurable
    rw [hvar, hm] at hv
    calc
      ∫ ω, |X ω - m| ^ (2 : ℝ) ∂P = ∫ ω, (X ω - m) ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [Real.rpow_two, sq_abs])
      _ = 2 * m := hv.symm
  rw [h1_int, one_mul, h2_eq, ← Real.sqrt_eq_rpow] at hcs
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ (one_mul _).symm))) hcs

/-- **Lemma S.16** (`\label{lemma: pwr pihat_G(h, vecrho, vecr) bd dist conc}`,
`arXiv:2410.05567v1` lines 1977--2086): normalized expectation bounds for the block-size
perturbation and residual concentration terms. -/
theorem expectation_blockExchangeable_approx_terms {K n : ℕ} [NeZero K] (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) (ρ r : Fin K → ℝ)
    (hρ : ∀ k : Fin K, ρ k ∈ Set.Ico 0 1) (hr_mem : ∀ k : Fin K, r k ∈ Set.Ioc 0 1)
    (hblk_diff : ∀ k : Fin K, |(blk k : ℝ) / n - r k| ≤ 1 / Real.sqrt n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → Fin n → ℝ} (hw_law : HasLaw w (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P)
    (hn_lb : (4 / Finset.univ.inf' Finset.univ_nonempty r) ^ 2 ≤ (n : ℝ)) :
    let e := finCongr hblk_sum
    let lamRes := (blockDiagResidualMatrix blk ρ).reindex e e
    let Z_blk := fun ω ↦ blockSubMeanZ blk (w ω ∘ e)
    let denom := fun ω ↦ Real.sqrt (∑ k : Fin K, r k * (ρ k * Z_blk ω k ^ 2 + 1 - ρ k))
    let r_min := Finset.univ.inf' Finset.univ_nonempty r
    (∫ ω, |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
        ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| / denom ω ∂P ≤
      Real.sqrt ((K : ℝ) / (n * r_min))) ∧
    (∫ ω, |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)| / denom ω ∂P ≤
      (20 / (Real.sqrt 3 * blockConcConst)) *
        (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) / (r_min * Real.sqrt n))) := by
  dsimp only
  set r_min := Finset.univ.inf' Finset.univ_nonempty r
  have hr_pos (k : Fin K) : 0 < r k := (hr_mem k).1
  have hr_le (k : Fin K) : r k ≤ 1 := (hr_mem k).2
  have hr_min_le (k : Fin K) : r_min ≤ r k := Finset.inf'_le r (Finset.mem_univ k)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_pos k
  have hr_min_le_one : r_min ≤ 1 := (hr_min_le 0).trans (hr_le 0)
  have hn_ge16 : (16 : ℝ) ≤ n := by
    have h4 : (4 : ℝ) ≤ 4 / r_min := by
      rw [le_div_iff₀ hr_min_pos]; nlinarith
    exact (by norm_num : (16 : ℝ) = 4 ^ 2).trans_le
      ((pow_le_pow_left₀ zero_le_four h4 2).trans hn_lb)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_sn : 1 / Real.sqrt n ≤ r_min / 4 := by
    have h1 : 4 / r_min ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hn_lb
    rw [div_le_div_iff₀ hsn_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := (div_le_iff₀ hr_min_pos).mp h1
    linarith
  have hblk_pos (k : Fin K) : 1 ≤ blk k := by
    have h1 : r k / 4 ≥ 1 / Real.sqrt n := by linarith [hinv_sn, hr_min_le k]
    have h2 : (blk k : ℝ) / n ≥ r k - 1 / Real.sqrt n := by
      have := (neg_le_abs _).trans (hblk_diff k)
      linarith
    have h3 : (0 : ℝ) < (blk k : ℝ) := by
      have : (0 : ℝ) < (blk k : ℝ) / n := by linarith [hr_pos k]
      exact (div_pos_iff_of_pos_right hn_pos).mp this
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h3)
  let e := finCongr hblk_sum
  let lamRes := (blockDiagResidualMatrix blk ρ).reindex e e
  let w' : Ω → Fin (∑ k : Fin K, blk k) → ℝ := fun ω ↦ w ω ∘ e
  let Z_blk := fun ω ↦ blockSubMeanZ blk (w' ω)
  let denom := fun ω ↦ Real.sqrt (∑ k : Fin K, r k * (ρ k * Z_blk ω k ^ 2 + 1 - ρ k))
  have hw'_law : HasLaw w' (Measure.pi fun _ ↦ gaussianReal 0 1) P :=
    hasLaw_comp_finCongr hblk_sum hw_law
  have hZ_law : HasLaw Z_blk (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P :=
    hasLaw_blockSubMeanZ_pi_gaussianReal blk hblk_pos hw'_law
  obtain ⟨_, hZ_marg⟩ := iIndepFun_eval_of_hasLaw_pi_gaussian hZ_law
  have hc_pos : 0 < ∑ k : Fin K, r k * (1 - ρ k) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hr_pos k) (sub_pos.mpr (hρ k).2)) Finset.univ_nonempty
  have hdenom_ge (ω : Ω) : Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) ≤ denom ω := by
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : 1 - ρ k ≤ ρ k * Z_blk ω k ^ 2 + 1 - ρ k := by
      linarith [mul_nonneg (hρ k).1 (sq_nonneg (Z_blk ω k))]
    exact mul_le_mul_of_nonneg_left h1 (hr_pos k).le
  have hdenom_pos (ω : Ω) : 0 < denom ω :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hc_pos) (hdenom_ge ω)
  have hdenom_aem : AEMeasurable denom P := by
    refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).add
        measurable_const).sub measurable_const)).comp_aemeasurable hZ_law.aemeasurable
  have hZsq_int (k : Fin K) : Integrable (fun ω ↦ Z_blk ω k ^ 2) P := by
    have hsq_law : HasLaw (fun ω ↦ Z_blk ω k ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
      simpa only [Function.comp_def, TauCeti.Probability.gaussianReal_map_sq] using
        (HasLaw.comp ⟨(continuous_pow 2).measurable.aemeasurable,
          TauCeti.Probability.gaussianReal_map_sq⟩ (hZ_marg k))
    have hint : Integrable (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1) := by
      have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
        (k := 1) zero_lt_one 1).2 (by norm_num)
      simp only [Real.rpow_one] at h1
      exact h1
    exact (integrable_map_measure aestronglyMeasurable_id hsq_law.aemeasurable).mp
      (by rwa [hsq_law.map_eq])
  have hZsq_exp (k : Fin K) : ∫ ω, Z_blk ω k ^ 2 ∂P = 1 := by
    have hsq_law : HasLaw (fun ω ↦ Z_blk ω k ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
      simpa only [Function.comp_def, TauCeti.Probability.gaussianReal_map_sq] using
        (HasLaw.comp ⟨(continuous_pow 2).measurable.aemeasurable,
          TauCeti.Probability.gaussianReal_map_sq⟩ (hZ_marg k))
    rw [hsq_law.integral_eq]
    simp
  refine ⟨?_, ?_⟩
  · -- Part (1)
    let S : Ω → ℝ := fun ω ↦ ∑ k : Fin K, ρ k * Z_blk ω k ^ 2
    have hS_nn (ω : Ω) : 0 ≤ S ω :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hρ k).1 (sq_nonneg _)
    have hS_int : Integrable S P :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hZsq_int k).const_mul (ρ k)
    have hsqrtS_mem2 : MemLp (fun ω ↦ Real.sqrt (S ω)) 2 P := by
      refine (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          hS_int.aemeasurable).aestronglyMeasurable).mpr ?_
      refine hS_int.congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Function.comp_apply, Real.sq_sqrt (hS_nn ω)]
    have hsqrtS_int : Integrable (fun ω ↦ Real.sqrt (S ω)) P :=
      hsqrtS_mem2.integrable one_le_two
    have hpt (ω : Ω) :
        |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
            ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| / denom ω ≤
          Real.sqrt (n * r_min)⁻¹ * Real.sqrt (S ω) := by
      by_cases hS0 : S ω = 0
      · have hzero (k : Fin K) : ρ k * Z_blk ω k ^ 2 = 0 := by
          have := Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ ↦ mul_nonneg (hρ j).1 (sq_nonneg (Z_blk ω j))) |>.mp hS0 k (Finset.mem_univ k)
          exact this
        have hnum0 : ∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
            ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2 = 0 := by
          simp only [← Finset.sum_sub_distrib,
            show ∀ k, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 - r k * ρ k * Z_blk ω k ^ 2 =
              ((blk k : ℝ) / n - r k) * (ρ k * Z_blk ω k ^ 2) by intro k; ring,
            hzero, mul_zero, Finset.sum_const_zero]
        rw [hnum0, abs_zero, zero_div, hS0, Real.sqrt_zero, mul_zero]
      · have hS_pos : 0 < S ω := lt_of_le_of_ne (hS_nn ω) (Ne.symm hS0)
        have hnum_le :
            |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
                ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| ≤
              (Real.sqrt n)⁻¹ * S ω := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hrew : (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 - r k * ρ k * Z_blk ω k ^ 2 =
              ((blk k : ℝ) / n - r k) * (ρ k * Z_blk ω k ^ 2) := by ring
          rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (hρ k).1 (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right ((hblk_diff k).trans_eq (one_div _))
            (mul_nonneg (hρ k).1 (sq_nonneg _))
        have hden_lo : Real.sqrt r_min * Real.sqrt (S ω) ≤ denom ω := by
          rw [← Real.sqrt_mul hr_min_pos.le]
          refine Real.sqrt_le_sqrt ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : r_min * (ρ k * Z_blk ω k ^ 2) ≤ r k * (ρ k * Z_blk ω k ^ 2) :=
            mul_le_mul_of_nonneg_right (hr_min_le k) (mul_nonneg (hρ k).1 (sq_nonneg _))
          have h2 : 0 ≤ r k * (1 - ρ k) := mul_nonneg (hr_pos k).le (sub_nonneg.mpr (hρ k).2.le)
          linarith [show r k * (ρ k * Z_blk ω k ^ 2 + 1 - ρ k) =
            r k * (ρ k * Z_blk ω k ^ 2) + r k * (1 - ρ k) by ring]
        have hden_lo_pos : 0 < Real.sqrt r_min * Real.sqrt (S ω) :=
          mul_pos (Real.sqrt_pos.mpr hr_min_pos) (Real.sqrt_pos.mpr hS_pos)
        calc
          |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
              ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| / denom ω
              ≤ ((Real.sqrt n)⁻¹ * S ω) / (Real.sqrt r_min * Real.sqrt (S ω)) :=
                div_le_div₀ (by positivity) hnum_le hden_lo_pos hden_lo
          _ = Real.sqrt (n * r_min)⁻¹ * Real.sqrt (S ω) := by
                rw [Real.sqrt_inv, Real.sqrt_mul hn_pos.le, mul_inv]
                have hS_sq : S ω = Real.sqrt (S ω) * Real.sqrt (S ω) :=
                  (Real.mul_self_sqrt (hS_nn ω)).symm
                conv_lhs => lhs; rhs; rw [hS_sq]
                field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hr_min_pos).ne',
                  hsn_pos.ne']
    have hint_lhs : Integrable (fun ω ↦
        |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
            ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| / denom ω) P := by
      refine Integrable.mono' (hsqrtS_int.const_mul (Real.sqrt (n * r_min)⁻¹)) ?_ ?_
      · refine AEMeasurable.aestronglyMeasurable ?_
        refine AEMeasurable.div (continuous_abs.measurable.comp_aemeasurable ?_) hdenom_aem
        exact ((Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul ((measurable_pi_apply k).pow_const 2)).sub
          (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul ((measurable_pi_apply k).pow_const 2))).comp_aemeasurable
          hZ_law.aemeasurable
      · refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hdenom_pos ω).le)]
        exact hpt ω
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
      (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun ω ↦ Real.sqrt_nonneg (S ω))
      (by simpa using memLp_const (1 : ℝ)) (by simpa using hsqrtS_mem2)
    have hsqrt_int_le : ∫ ω, Real.sqrt (S ω) ∂P ≤ Real.sqrt K := by
      have h1 : (∫ _ω : Ω, (1 : ℝ) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = 1 := by simp
      have h2 : ∫ ω, Real.sqrt (S ω) ^ (2 : ℝ) ∂P = ∑ k : Fin K, ρ k := by
        calc
          ∫ ω, Real.sqrt (S ω) ^ (2 : ℝ) ∂P = ∫ ω, S ω ∂P :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by
              dsimp only; rw [Real.rpow_two, Real.sq_sqrt (hS_nn ω)])
          _ = ∑ k : Fin K, ∫ ω, ρ k * Z_blk ω k ^ 2 ∂P :=
            integral_finsetSum Finset.univ fun k _ ↦ (hZsq_int k).const_mul (ρ k)
          _ = ∑ k : Fin K, ρ k := by
            simp only [integral_const_mul, hZsq_exp, mul_one]
      rw [h1, one_mul, h2, ← Real.sqrt_eq_rpow] at hcs
      have hsum_leK : ∑ k : Fin K, ρ k ≤ K := by
        calc
          ∑ k : Fin K, ρ k ≤ ∑ _k : Fin K, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (hρ k).2.le
          _ = K := by simp
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω ↦ (one_mul _).symm))) ?_
      exact hcs.trans (Real.sqrt_le_sqrt hsum_leK)
    calc
      ∫ ω, |∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z_blk ω k ^ 2 -
          ∑ k : Fin K, r k * ρ k * Z_blk ω k ^ 2| / denom ω ∂P
          ≤ ∫ ω, Real.sqrt (n * r_min)⁻¹ * Real.sqrt (S ω) ∂P :=
            integral_mono hint_lhs (hsqrtS_int.const_mul _) hpt
      _ = Real.sqrt (n * r_min)⁻¹ * ∫ ω, Real.sqrt (S ω) ∂P := integral_const_mul _ _
      _ ≤ Real.sqrt (n * r_min)⁻¹ * Real.sqrt K :=
            mul_le_mul_of_nonneg_left hsqrt_int_le (Real.sqrt_nonneg _)
      _ = Real.sqrt ((K : ℝ) / (n * r_min)) := by
            rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg K), div_eq_mul_inv]
  · -- Part (2)
    have hS_law (k : Fin K) :
        HasLaw (fun ω ↦ blockSubSumSq blk (w' ω) k)
          (TauCeti.Probability.chiSquaredMeasure (blk k)) P :=
      hasLaw_blockSubSumSq_chiSquared blk hw'_law k
    have hS_mem2 (k : Fin K) : MemLp (fun ω ↦ blockSubSumSq blk (w' ω) k) 2 P := by
      have h_id_mem2 : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.chiSquaredMeasure (blk k)) := by
        refine memLp_two_iff_integrable_sq (aestronglyMeasurable_id) |>.mpr ?_
        simpa [Real.rpow_two] using (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff
          (Nat.cast_pos.mpr (hblk_pos k)) 2).2 (by linarith [Nat.cast_nonneg (α := ℝ) (blk k)])
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hS_law k).aemeasurable).mp
        ((hS_law k).map_eq.symm ▸ h_id_mem2)
    have hS_mean (k : Fin K) : ∫ ω, blockSubSumSq blk (w' ω) k ∂P = (blk k : ℝ) := by
      rw [(hS_law k).integral_eq]
      exact TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg _)
    have hS_var (k : Fin K) : Var[fun ω ↦ blockSubSumSq blk (w' ω) k; P] = 2 * (blk k : ℝ) := by
      have hid : IdentDistrib (fun ω ↦ blockSubSumSq blk (w' ω) k) id
          P (TauCeti.Probability.chiSquaredMeasure (blk k)) :=
        ⟨(hS_law k).aemeasurable, aemeasurable_id,
          (hS_law k).map_eq.trans Measure.map_id.symm⟩
      rw [hid.variance_eq]
      exact TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg _)
    have hterm_exp (k : Fin K) :
        ∫ ω, |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| ∂P ≤
          (Real.sqrt (5 / 2) + 1) / (r_min * Real.sqrt n) := by
      have hn_r_pos : 0 < (n : ℝ) * r k := mul_pos hn_pos (hr_pos k)
      have h_pt (ω : Ω) : |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| ≤
          ((n : ℝ) * r k)⁻¹ * |blockSubSumSq blk (w' ω) k - (blk k : ℝ)| +
            |(blk k : ℝ) / ((n : ℝ) * r k) - 1| := by
        have hrew : blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1 =
            ((n : ℝ) * r k)⁻¹ * (blockSubSumSq blk (w' ω) k - (blk k : ℝ)) +
              ((blk k : ℝ) / ((n : ℝ) * r k) - 1) := by
          field_simp [hn_r_pos.ne']
          ring
        rw [hrew]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_r_pos)]
      have hint_sub : Integrable (fun ω ↦ |blockSubSumSq blk (w' ω) k - (blk k : ℝ)|) P :=
        ((hS_mem2 k).sub (memLp_const _)).integrable one_le_two |>.abs
      have hint_lhs : Integrable (fun ω ↦ |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1|) P :=
        (((hS_mem2 k).integrable one_le_two).div_const _ |>.sub (integrable_const 1)).abs
      have h_int_le : ∫ ω, |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| ∂P ≤
          ((n : ℝ) * r k)⁻¹ * Real.sqrt (2 * (blk k : ℝ)) +
            |(blk k : ℝ) / ((n : ℝ) * r k) - 1| := by
        calc
          ∫ ω, |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| ∂P
              ≤ ∫ ω, (((n : ℝ) * r k)⁻¹ * |blockSubSumSq blk (w' ω) k - (blk k : ℝ)| +
                  |(blk k : ℝ) / ((n : ℝ) * r k) - 1|) ∂P :=
                integral_mono hint_lhs ((hint_sub.const_mul _).add (integrable_const _)) h_pt
          _ = ((n : ℝ) * r k)⁻¹ * ∫ ω, |blockSubSumSq blk (w' ω) k - (blk k : ℝ)| ∂P +
                |(blk k : ℝ) / ((n : ℝ) * r k) - 1| := by
                rw [integral_add (hint_sub.const_mul _) (integrable_const _), integral_const_mul,
                  integral_const, probReal_univ, one_smul]
          _ ≤ ((n : ℝ) * r k)⁻¹ * Real.sqrt (2 * (blk k : ℝ)) +
                |(blk k : ℝ) / ((n : ℝ) * r k) - 1| := by
                gcongr
                exact l2_abs_sub_le_sqrt_variance (hS_mem2 k) (hS_mean k) (hS_var k)
      have h1 : ((n : ℝ) * r k)⁻¹ * Real.sqrt (2 * (blk k : ℝ)) ≤
          Real.sqrt (5 / 2) / (r_min * Real.sqrt n) := by
        have hblk_le : (blk k : ℝ) ≤ (5 / 4 : ℝ) * n * r k := by
          have hd := (le_abs_self _).trans (hblk_diff k)
          have hle : (blk k : ℝ) / n ≤ r k + r k / 4 := by
            linarith [hinv_sn, show r_min / 4 ≤ r k / 4 by linarith [hr_min_le k]]
          calc
            (blk k : ℝ) = ((blk k : ℝ) / n) * n := (div_mul_cancel₀ _ hn_pos.ne').symm
            _ ≤ (r k + r k / 4) * n := mul_le_mul_of_nonneg_right hle hn_pos.le
            _ = (5 / 4 : ℝ) * n * r k := by ring
        have hsq_le : Real.sqrt (2 * (blk k : ℝ)) ≤
            Real.sqrt (5 / 2) * Real.sqrt n * Real.sqrt (r k) := by
          calc
            Real.sqrt (2 * (blk k : ℝ)) ≤ Real.sqrt ((5 / 2 : ℝ) * n * r k) :=
              Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt (5 / 2) * Real.sqrt n * Real.sqrt (r k) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hr_le_sqrt : r_min ≤ Real.sqrt (r k) := by
          have hsq : r k ^ 2 ≤ r k := by nlinarith [hr_pos k, hr_le k]
          exact (hr_min_le k).trans (Real.le_sqrt_of_sq_le hsq)
        calc
          ((n : ℝ) * r k)⁻¹ * Real.sqrt (2 * (blk k : ℝ))
              ≤ ((n : ℝ) * r k)⁻¹ * (Real.sqrt (5 / 2) * Real.sqrt n * Real.sqrt (r k)) :=
                mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hn_r_pos.le)
          _ = Real.sqrt (5 / 2) / (Real.sqrt (r k) * Real.sqrt n) := by
                have h_n : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
                  (Real.mul_self_sqrt hn_pos.le).symm
                have h_r : r k = Real.sqrt (r k) * Real.sqrt (r k) :=
                  (Real.mul_self_sqrt (hr_pos k).le).symm
                conv_lhs => lhs; arg 1; rw [h_n, h_r]
                field_simp [hsn_pos.ne', (Real.sqrt_pos.mpr (hr_pos k)).ne']
          _ ≤ Real.sqrt (5 / 2) / (r_min * Real.sqrt n) :=
                div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
                  (mul_pos hr_min_pos hsn_pos) (mul_le_mul_of_nonneg_right hr_le_sqrt hsn_pos.le)
      have h2 : |(blk k : ℝ) / ((n : ℝ) * r k) - 1| ≤ 1 / (r_min * Real.sqrt n) := by
        have hrew : (blk k : ℝ) / ((n : ℝ) * r k) - 1 = ((blk k : ℝ) / n - r k) / r k := by
          field_simp [hn_pos.ne', (hr_pos k).ne']
        rw [hrew, abs_div, abs_of_pos (hr_pos k)]
        calc
          |(blk k : ℝ) / n - r k| / r k ≤ (1 / Real.sqrt n) / r k :=
            div_le_div_of_nonneg_right (hblk_diff k) (hr_pos k).le
          _ ≤ (1 / Real.sqrt n) / r_min :=
            div_le_div_of_nonneg_left (by positivity) hr_min_pos (hr_min_le k)
          _ = 1 / (r_min * Real.sqrt n) := by rw [div_div, mul_comm]
      linarith [add_le_add h1 h2, show Real.sqrt (5 / 2) / (r_min * Real.sqrt n) +
        1 / (r_min * Real.sqrt n) = (Real.sqrt (5 / 2) + 1) / (r_min * Real.sqrt n) by ring]
    have hpt_comb (ω : Ω) :
        |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)| / denom ω ≤
          (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ *
            ∑ k : Fin K, (1 - ρ k) * r k * |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| := by
      have hquad :
          (w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k) =
          ∑ k : Fin K, (1 - ρ k) * r k * (blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1) := by
        rw [dotProduct_reindex_mulVec e (blockDiagResidualMatrix blk ρ) (w ω),
          dotProduct_blockDiagResidualMatrix_mulVec blk ρ (w' ω), Finset.sum_div,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hn_pos.ne', (hr_pos k).ne']
      have hnum_le :
          |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)| ≤
          ∑ k : Fin K, (1 - ρ k) * r k * |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| := by
        rw [hquad]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hρ k).2.le) (hr_pos k).le)]
      have hden_le := hdenom_ge ω
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul ((inv_le_inv₀ (hdenom_pos ω) (Real.sqrt_pos.mpr hc_pos)).2 hden_le)
        hnum_le (abs_nonneg _) (by positivity)
    let term (k : Fin K) (ω : Ω) : ℝ :=
      (1 - ρ k) * r k * |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1|
    have hint_term (k : Fin K) : Integrable (term k) P :=
      (((((hS_mem2 k).integrable one_le_two).div_const _).sub
        (integrable_const 1)).abs).const_mul _
    have hint_rhs_sum : Integrable (fun ω ↦ ∑ k : Fin K, term k ω) P :=
      MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hint_term k
    have hint_lhs : Integrable (fun ω ↦
        |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)| / denom ω) P := by
      refine Integrable.mono'
        (hint_rhs_sum.const_mul (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹)
        ?_ (ae_of_all _ fun ω ↦ ?_)
      · refine AEMeasurable.aestronglyMeasurable ?_
        refine AEMeasurable.div (continuous_abs.measurable.comp_aemeasurable ?_) hdenom_aem
        exact (((Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_pi_apply i).mul (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j))).div_const _).sub
          measurable_const).comp_aemeasurable hw_law.aemeasurable
      · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hdenom_pos ω).le)]
        exact hpt_comb ω
    have hconst_le : Real.sqrt (5 / 2) + 1 ≤ 20 / (Real.sqrt 3 * blockConcConst) := by
      have hsqrt52 : Real.sqrt (5 / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
      have h_lo : (960 : ℝ) ≤ 20 / (Real.sqrt 3 * blockConcConst) := by
        rw [blockConcConst_def,
          le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]
        nlinarith [hsqrt3]
      linarith
    calc
      ∫ ω, |(w ω ⬝ᵥ (lamRes *ᵥ w ω)) / n - ∑ k : Fin K, r k * (1 - ρ k)| / denom ω ∂P
          ≤ ∫ ω, (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ *
              ∑ k : Fin K, term k ω ∂P :=
            integral_mono hint_lhs (hint_rhs_sum.const_mul _) hpt_comb
      _ = (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ *
            ∑ k : Fin K, (1 - ρ k) * r k *
              ∫ ω, |blockSubSumSq blk (w' ω) k / ((n : ℝ) * r k) - 1| ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_term k]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ *
            ∑ k : Fin K, (1 - ρ k) * r k * ((Real.sqrt (5 / 2) + 1) / (r_min * Real.sqrt n)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (hterm_exp k)
              (mul_nonneg (sub_nonneg.mpr (hρ k).2.le) (hr_pos k).le)
      _ = Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) *
            ((Real.sqrt (5 / 2) + 1) / (r_min * Real.sqrt n)) := by
            rw [← Finset.sum_mul,
              show ∑ k : Fin K, (1 - ρ k) * r k = ∑ k : Fin K, r k * (1 - ρ k) from
                Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, ← mul_assoc]
            congr 1
            have hs_pos : 0 < Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) := Real.sqrt_pos.mpr hc_pos
            calc
              (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ * ∑ k : Fin K, r k * (1 - ρ k)
                  = (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)))⁻¹ *
                      (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) *
                        Real.sqrt (∑ k : Fin K, r k * (1 - ρ k))) := by
                      rw [Real.mul_self_sqrt hc_pos.le]
              _ = Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      _ ≤ Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) *
            ((20 / (Real.sqrt 3 * blockConcConst)) / (r_min * Real.sqrt n)) := by
            gcongr
      _ = (20 / (Real.sqrt 3 * blockConcConst)) *
            (Real.sqrt (∑ k : Fin K, r k * (1 - ρ k)) / (r_min * Real.sqrt n)) := by ring

end LemmaS16

/-! ### 4. Lemma S.17: Exponential Tail for Weighted $\chi_1^2$ Sums -/

section LemmaS17

/-- General sub-gamma upper tail for a convex-subsum weighted sum of independent $\chi_1^2$
variables with weights `0 ≤ a k`, `∑ k, a k ≤ 1` when `Real.exp 2 ≤ n`. -/
theorem prob_sum_weighted_sq_sub_gt_le {K n : ℕ} (a : Fin K → ℝ) (ha_nn : ∀ k : Fin K, 0 ≤ a k)
    (ha_sum : ∑ k : Fin K, a k ≤ 1) (hn_exp : Real.exp 2 ≤ (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin K → ℝ} (hZ_law : HasLaw Z (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P) :
    P.real {ω | Real.log n / (2 * blockConcConst) <
        ∑ k : Fin K, a k * Z ω k ^ 2 - ∑ k : Fin K, a k} ≤ 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) hn_exp
  have hlog_ge : 2 ≤ Real.log n := by
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 2) hn_pos).2 hn_exp
  obtain ⟨hZ_ind, hZ_marg⟩ := iIndepFun_eval_of_hasLaw_pi_gaussian hZ_law
  have hsg_k (k : Fin K) :
      HasSubGammaMGF (fun ω ↦ a k * (Z ω k ^ 2 - 1)) (2 * Real.toNNReal (a k)) 2 P := by
    have hsq_law : HasLaw (fun ω ↦ Z ω k ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
      simpa only [Function.comp_def, TauCeti.Probability.gaussianReal_map_sq] using
        (HasLaw.comp ⟨(continuous_pow 2).measurable.aemeasurable,
          TauCeti.Probability.gaussianReal_map_sq⟩ (hZ_marg k))
    have hsg_sq : HasTwoSidedSubGammaMGF (fun ω ↦ Z ω k ^ 2 - 1) 2 2 P := by
      have h0 : HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - ((1 : ℝ≥0) : ℝ))
          (2 * (1 : ℝ≥0)) 2 (P.map fun ω ↦ Z ω k ^ 2) := by
        rw [hsq_law.map_eq]
        exact hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1
      exact ((h0.of_map hsq_law.aemeasurable).mono (by norm_num) le_rfl).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have h_mul := hsg_sq.right.const_mul_nonneg (Real.toNNReal (a k))
    have ha_le1 : a k ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ k)).trans ha_sum
    have hv_le : Real.toNNReal (a k) ^ 2 * 2 ≤ 2 * Real.toNNReal (a k) := by
      apply NNReal.coe_le_coe.mp
      push_cast
      rw [Real.coe_toNNReal _ (ha_nn k)]
      nlinarith [ha_nn k, ha_le1]
    have hc_le : Real.toNNReal (a k) * 2 ≤ 2 := by
      apply NNReal.coe_le_coe.mp
      push_cast
      rw [Real.coe_toNNReal _ (ha_nn k)]
      linarith
    simpa [Real.coe_toNNReal _ (ha_nn k)] using h_mul.mono hv_le hc_le
  have hsum_sg :
      HasSubGammaMGF (fun ω ↦ ∑ k : Fin K, a k * (Z ω k ^ 2 - 1)) 2 2 P := by
    have hind : iIndepFun (fun k ω ↦ a k * (Z ω k ^ 2 - 1)) P :=
      hZ_ind.comp (fun k (x : ℝ) ↦ a k * (x ^ 2 - 1)) fun k ↦ by fun_prop
    have hs := HasSubGammaMGF.sum_of_iIndepFun hind (s := Finset.univ) fun k _ ↦ hsg_k k
    have hv : ∑ k : Fin K, 2 * Real.toNNReal (a k) ≤ 2 := by
      apply NNReal.coe_le_coe.mp
      push_cast
      simp_rw [Real.coe_toNNReal _ (ha_nn _), ← Finset.mul_sum]
      linarith
    have hc : Finset.univ.sup (fun _ : Fin K ↦ (2 : ℝ≥0)) ≤ 2 :=
      Finset.sup_le fun _ _ ↦ le_rfl
    exact hs.mono hv hc
  set t := Real.log n / (2 * blockConcConst)
  have ht_eq : t = 48 * Real.log n := by simp [t, blockConcConst_def]; ring
  have ht_nn : 0 ≤ t := by rw [ht_eq]; linarith
  have hsub : {ω | t < ∑ k : Fin K, a k * Z ω k ^ 2 - ∑ k : Fin K, a k} ⊆
      {ω | t ≤ ∑ k : Fin K, a k * (Z ω k ^ 2 - 1)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    exact hω.le
  have htail := hsum_sg.measureReal_ge_le ht_nn
  have hexp_le :
      Real.exp (-t ^ 2 / (2 * (((2 : ℝ≥0) : ℝ) + ((2 : ℝ≥0) : ℝ) * t))) ≤ 1 / Real.sqrt n := by
    have hsqrt_eq : 1 / Real.sqrt n = Real.exp (-((1 / 2 : ℝ) * Real.log n)) := by
      rw [show -((1 / 2 : ℝ) * Real.log n) = Real.log n * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hsqrt_eq]
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < 2 * (2 + 2 * t) := by linarith
    push_cast
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos, ht_eq]
    nlinarith [hlog_ge]
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans htail).trans hexp_le

/-- **Lemma S.17** (`\label{lemma: power pihat_G(h, vecrho, vecr) I2 I3}`,
`arXiv:2410.05567v1` lines 2089--2122): exponential upper tail bounds for both `r k * ρ k` and
`(blk k / n) * ρ k` weighted sums of independent $\chi_1^2$ variables. -/
theorem prob_blockWeight_chiSq_sub_gt_le {K n : ℕ} (blk : Fin K → ℕ)
    (hblk_sum : ∑ k : Fin K, blk k = n) (hn_exp : Real.exp 2 ≤ (n : ℝ))
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ : Fin K → ℝ) (hρ : ∀ k : Fin K, ρ k ∈ Set.Icc 0 (1 - c_min))
    (r : Fin K → ℝ) (hr_mem : ∀ k : Fin K, r k ∈ Set.Ioc 0 1) (hr_sum : ∑ k : Fin K, r k = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin K → ℝ} (hZ_law : HasLaw Z (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1) P) :
    P.real {ω | Real.log n / (2 * blockConcConst) <
        ∑ k : Fin K, r k * ρ k * Z ω k ^ 2 - ∑ k : Fin K, r k * ρ k} ≤ 1 / Real.sqrt n ∧
      P.real {ω | Real.log n / (2 * blockConcConst) <
        ∑ k : Fin K, (blk k : ℝ) / n * ρ k * Z ω k ^ 2 -
          ∑ k : Fin K, (blk k : ℝ) / n * ρ k} ≤ 1 / Real.sqrt n := by
  have hρ_le1 (k : Fin K) : ρ k ≤ 1 := by linarith [(hρ k).2, hc_min.1]
  have hr_sum_le : ∑ k : Fin K, r k * ρ k ≤ 1 := by
    calc
      ∑ k : Fin K, r k * ρ k ≤ ∑ k : Fin K, r k * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hρ_le1 k) (hr_mem k).1.le
      _ = 1 := by simp [hr_sum]
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 2) hn_exp
  have hblk_sum_le : ∑ k : Fin K, (blk k : ℝ) / n * ρ k ≤ 1 := by
    calc
      ∑ k : Fin K, (blk k : ℝ) / n * ρ k ≤ ∑ k : Fin K, (blk k : ℝ) / n * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hρ_le1 k) (by positivity)
      _ = (∑ k : Fin K, (blk k : ℝ)) / n := by simp [Finset.sum_div]
      _ = 1 := by exact_mod_cast (by rw [← Nat.cast_sum, hblk_sum, div_self hn_pos.ne'] :
          (∑ k : Fin K, (blk k : ℝ)) / n = 1)
  exact ⟨prob_sum_weighted_sq_sub_gt_le (fun k ↦ r k * ρ k)
      (fun k ↦ mul_nonneg (hr_mem k).1.le (hρ k).1) hr_sum_le hn_exp hZ_law,
    prob_sum_weighted_sq_sub_gt_le (fun k ↦ (blk k : ℝ) / n * ρ k)
      (fun k ↦ mul_nonneg (by positivity) (hρ k).1) hblk_sum_le hn_exp hZ_law⟩

end LemmaS17

end Papers.arxiv_2410_05567
