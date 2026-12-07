module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_11028.Defs
public import Papers.arxiv_2310_11028.DynamicRangeCounterexample
public import Papers.arxiv_2310_11028.GaussianEqualization
public import Papers.arxiv_2310_11028.Preliminaries

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Counterexample to Unrepaired Unsaturated LPLR Error Bound (`arXiv:2310.11028v1`)

Universal-constant counterexample refuting the unrepaired unsaturated-event expected-error bound
for randomized `LPLR` factorization across every `C > 0` on genuine full-column-rank `d² × d`
matrices satisfying all standing and local assumptions of the paper, proved under standard Lean
axioms.

## Main declarations

- `counterexample_lplr_unsaturated_unrepaired`, `not_exists_const_lplr_unsaturated_unrepaired`.

## Source correspondence

- `\label{lem:lplr-approximation-result-quantizers-unsaturated}` (`arXiv:2310.11028v1`,
  `main.tex` lines 2004–2045): `counterexample_lplr_unsaturated_unrepaired`,
  `not_exists_const_lplr_unsaturated_unrepaired`.

## Formalization Notes

- In `\label{lem:lplr-approximation-result-quantizers-unsaturated}` (`arXiv:2310.11028v1`,
  `main.tex` lines 2004–2045), equation
  `\label{eq:low-precision-low-rank-approximation-error-step2}` substitutes the unrepaired sketched
  quantized least-squares factor `m² / (d - m - 1)` into the first-quantizer bit-budget threshold
  `B₁`, putting `γ - 1 - 1 / m` in the denominator inside `log₂`. For every `C > 0`, on a
  Householder-constructed full-column-rank matrix `A ∈ ℝ^{d² × d}` (`A.rank = d`) with `k = 1`,
  `m = 3`, `R = 1`, and `ε = 1 / 50` at sufficiently large `d`, both quantizers remain unsaturated
  with probability at least `4 / 5` while the `d² - d` zero rows inject quantization noise of
  minimum singular value at least `20`, forcing the unsaturated expected squared Frobenius error
  above `1 / 3` whereas `(1 + k / (m - k - 1)) ‖A_k - A‖_F² + 3 ε / 4 < 1 / 3`.
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

/-! ### 1. Unsaturated-event measurability and integrability -/

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma integrable_unsat_indicator {n d m B₁ B₂ : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hB₁ : 1 ≤ B₁) (hR₂ : 0 < R₂) (hB₂ : 1 ≤ B₂) :
    let Ω := Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ
    let μ := (scaledSketchMeasure d m).prod
      ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
    let Ecal : Set Ω := {ω | (A * ω.1).entryMaxNorm ≤ R₁ ∧
      ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R₂}
    let g : Ω → ℝ := fun ω ↦ Ecal.indicator (fun ω ↦
      let L := ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
      ‖L * ditheredMatrixQuant R₂ B₂ (L.pinv * A) ω.2.2 - A‖ ^ 2) ω
    MeasurableSet Ecal ∧ Integrable g μ := by
  intro Ω μ Ecal g
  have hm_AS : Measurable fun ω : Ω ↦ A * ω.1 := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_fst)
  have hm_L : Measurable fun ω : Ω ↦ ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1 :=
    (measurable_ditheredMatrixQuant R₁ B₁).comp
      (hm_AS.prodMk (measurable_fst.comp measurable_snd))
  have hm_W : Measurable fun ω : Ω ↦
      (ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A :=
    TauCeti.measurable_matrix_mul.comp
      ((Matrix.measurable_pinv.comp hm_L).prodMk measurable_const)
  have hm_R : Measurable fun ω : Ω ↦
      ditheredMatrixQuant R₂ B₂ ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A) ω.2.2 :=
    (measurable_ditheredMatrixQuant R₂ B₂).comp
      (hm_W.prodMk (measurable_snd.comp measurable_snd))
  have hm_set₁ : MeasurableSet {ω : Ω | (A * ω.1).entryMaxNorm ≤ R₁} := by
    rw [show {ω : Ω | (A * ω.1).entryMaxNorm ≤ R₁} =
        ⋂ (i : Fin n) (j : Fin m), {ω | |(A * ω.1) i j| ≤ R₁} by
      ext ω; simp [Matrix.entryMaxNorm_le_iff, hR₁.le]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp hm_AS))
      measurable_const
  have hm_set₂ : MeasurableSet {ω : Ω |
      ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R₂} := by
    rw [show {ω : Ω | ((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R₂} =
        ⋂ (i : Fin m) (j : Fin d),
          {ω | |((ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1).pinv * A) i j| ≤ R₂} by
      ext ω; simp [Matrix.entryMaxNorm_le_iff, hR₂.le]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((Matrix.measurable_apply (i := i) (j := j)).comp hm_W))
      measurable_const
  have hEcal_meas : MeasurableSet Ecal := hm_set₁.inter hm_set₂
  have hm_LR := TauCeti.measurable_matrix_mul.comp (hm_L.prodMk hm_R)
  have hm_prod : Measurable fun ω : Ω ↦
      let L := ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
      ‖L * ditheredMatrixQuant R₂ B₂ (L.pinv * A) ω.2.2 - A‖ ^ 2 := by
    simp_rw [frobenius_sq_eq_sum_sq, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
      (((Matrix.measurable_apply (i := i) (j := l)).comp hm_LR).sub_const (A i l)).pow_const 2
  set M_bound := (n : ℝ) * (d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2
  refine ⟨hEcal_meas, Integrable.of_bound (hm_prod.indicator hEcal_meas).aestronglyMeasurable
    M_bound (Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only [g]
  by_cases hω : ω ∈ Ecal
  · rw [indicator_of_mem hω, Real.norm_of_nonneg (sq_nonneg _), frobenius_sq_eq_sum_sq]
    set L := ditheredMatrixQuant R₁ B₁ (A * ω.1) ω.2.1
    set R_mat := ditheredMatrixQuant R₂ B₂ (L.pinv * A) ω.2.2
    have hL : ∀ i j, |L i j| ≤ R₁ := fun i j ↦ by
      dsimp only [L]; rw [ditheredMatrixQuant_apply]
      exact abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := ω.2.1 i j) hR₁ hB₁
        ((Matrix.abs_entry_le_entryMaxNorm (A * ω.1) i j).trans hω.1)).1
    have hR : ∀ j l, |R_mat j l| ≤ R₂ := fun j l ↦ by
      dsimp only [R_mat]; rw [ditheredMatrixQuant_apply]
      exact abs_le.mpr (ditheredScalarQuant_mem_Icc_and_abs_sub_le (u := ω.2.2 j l) hR₂ hB₂
        ((Matrix.abs_entry_le_entryMaxNorm (L.pinv * A) j l).trans hω.2)).1
    have hentry : ∀ (i : Fin n) (l : Fin d),
        |(L * R_mat - A) i l| ≤ (m : ℝ) * R₁ * R₂ + A.entryMaxNorm := fun i l ↦ by
      rw [Matrix.sub_apply]
      have hmul : |(L * R_mat) i l| ≤ (m : ℝ) * R₁ * R₂ := by
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (R₁ * R₂) fun j _ ↦ ?_).trans_eq
          (by simp [nsmul_eq_mul, mul_assoc])
        rw [abs_mul]; exact mul_le_mul (hL i j) (hR j l) (abs_nonneg _) hR₁.le
      exact (abs_sub _ _).trans (add_le_add hmul (Matrix.abs_entry_le_entryMaxNorm A i l))
    have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∑ l : Fin d, (L * R_mat - A) i l ^ 2 ≤
          (d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2 := fun i _ ↦ by
      refine (Finset.sum_le_card_nsmul _ _ (((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2)
        fun l _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry i l) 2
    exact (Finset.sum_le_card_nsmul _ _ ((d : ℝ) * ((m : ℝ) * R₁ * R₂ + A.entryMaxNorm) ^ 2)
      hrow).trans_eq (by simp [M_bound, nsmul_eq_mul, mul_assoc])
  · rw [indicator_of_notMem hω, norm_zero]; positivity

/-! ### 2. Householder full-column-rank witness matrix and exact singular values -/

private noncomputable def unsatHouseholderVec (d : ℕ) : Fin d → ℝ :=
  fun i ↦ (if (i : ℕ) = 0 then (1 : ℝ) else 0) - 1 / Real.sqrt (d : ℝ)

private noncomputable def unsatHouseholderMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  let u := unsatHouseholderVec d
  let β := ∑ r : Fin d, u r ^ 2
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (2 / β) * u i * u j

private lemma unsatHouseholderMat_props {d : ℕ} (hd : 4 ≤ d) :
    (unsatHouseholderMat d)ᵀ = unsatHouseholderMat d ∧
      (unsatHouseholderMat d)ᵀ * unsatHouseholderMat d = 1 ∧
      ∀ l : Fin d, unsatHouseholderMat d ⟨0, by omega⟩ l = 1 / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 4 ≤ d by omega))
  set u := unsatHouseholderVec d
  set β := ∑ r : Fin d, u r ^ 2
  have hsq_inv : (1 / Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le, one_div]
  have hu_sq : ∀ r : Fin d, u r ^ 2 = (if (r : ℕ) = 0 then (1 : ℝ) else 0) -
      (if (r : ℕ) = 0 then 2 / Real.sqrt (d : ℝ) else 0) + (d : ℝ)⁻¹ := fun r ↦ by
    dsimp only [u, unsatHouseholderVec]
    by_cases hr : (r : ℕ) = 0 <;> simp only [hr, ↓reduceIte] <;> linear_combination hsq_inv
  have hsum0 : ∀ c : ℝ, (∑ r : Fin d, if (r : ℕ) = 0 then c else 0) = c := fun c ↦ by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro r _ hr; have hne : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hβ_eq : β = 2 * (1 - 1 / Real.sqrt (d : ℝ)) := by
    dsimp [β]; simp_rw [hu_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne']; ring
  have h1_sub_pos : 0 < 1 - 1 / Real.sqrt (d : ℝ) := by
    linarith [one_div_le_one_div_of_le two_pos hsqrt_ge]
  have hβ_ne : β ≠ 0 := by rw [hβ_eq]; positivity
  refine ⟨by ext i j; simp only [unsatHouseholderMat, Matrix.transpose_apply, Matrix.of_apply,
    eq_comm]; ring, ?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    set c := 2 / β
    have hc_id : 2 * c - c ^ 2 * β = 0 := by dsimp [c]; field_simp [hβ_ne]; ring
    have hterm : ∀ r : Fin d, (unsatHouseholderMat d)ᵀ i r * unsatHouseholderMat d r j =
        (if r = i then if i = j then (1 : ℝ) else 0 else 0) -
          (if r = i then c * u i * u j else 0) - (if r = j then c * u i * u j else 0) +
          c ^ 2 * u i * u j * u r ^ 2 := fun r ↦ by
      simp only [unsatHouseholderMat, Matrix.transpose_apply, Matrix.of_apply]
      change ((if r = i then (1 : ℝ) else 0) - c * u r * u i) *
        ((if r = j then (1 : ℝ) else 0) - c * u r * u j) = _
      by_cases hri : r = i
      · subst hri
        by_cases hrj : r = j
        · subst hrj; simp only [↓reduceIte]; ring
        · simp only [↓reduceIte, hrj]; ring
      · by_cases hrj : r = j
        · subst hrj; simp only [hri, ↓reduceIte]; ring
        · simp only [hri, hrj, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (if i = j then (1 : ℝ) else 0) - c * u i * u j - c * u i * u j +
      c ^ 2 * u i * u j * β = if i = j then 1 else 0
    linear_combination -(u i * u j) * hc_id
  · intro l; simp only [unsatHouseholderMat, Matrix.of_apply]
    change (if (⟨0, by omega⟩ : Fin d) = l then (1 : ℝ) else 0) -
      (2 / β) * u ⟨0, by omega⟩ * u l = 1 / Real.sqrt (d : ℝ)
    have hu0 : u ⟨0, by omega⟩ = 1 - 1 / Real.sqrt (d : ℝ) := by simp [u, unsatHouseholderVec]
    have hsqrt_sub_ne : Real.sqrt (d : ℝ) - 1 ≠ 0 := by linarith
    have hmul1 : (2 / β) * u ⟨0, by omega⟩ = 1 := by
      rw [hβ_eq, hu0]; field_simp [h1_sub_pos.ne', hsqrt_sub_ne]
    rw [hmul1, one_mul]
    by_cases hl : (l : ℕ) = 0
    · have hl' : (⟨0, by omega⟩ : Fin d) = l := Fin.ext hl.symm
      simp only [hl', ↓reduceIte, u, unsatHouseholderVec, hl]; ring
    · have hl' : (⟨0, by omega⟩ : Fin d) ≠ l := fun h ↦ hl (congrArg Fin.val h).symm
      simp only [hl', ↓reduceIte, u, unsatHouseholderVec, hl]; ring

private noncomputable def unsatCexMat (d : ℕ) : Matrix (Fin (d ^ 2)) (Fin d) ℝ :=
  Matrix.of fun i l ↦
    if h : (i : ℕ) < d then
      (if (i : ℕ) = 0 then (1 : ℝ) else 1 / (1000 * (d : ℝ))) * unsatHouseholderMat d ⟨i.1, h⟩ l
    else 0

private def unsatTopEye (d : ℕ) : Matrix (Fin (d ^ 2)) (Fin (min (d ^ 2) d)) ℝ :=
  Matrix.of fun i r ↦ if (i : ℕ) = (r : ℕ) then 1 else 0

private noncomputable def unsatSVD (d : ℕ) : Matrix.CompactSVD (d ^ 2) d (min (d ^ 2) d) :=
  ⟨unsatTopEye d,
    fun r ↦ if (r : ℕ) = 0 then (1 : ℝ) else 1 / (1000 * (d : ℝ)),
    (unsatHouseholderMat d).submatrix id (Fin.castLE (min_le_right (d ^ 2) d))⟩

private lemma isOrderedThinSVD_unsatSVD {d : ℕ} (hd : 4 ≤ d) :
    (unsatSVD d).IsOrderedThinSVD (unsatCexMat d) := by
  have hd4_real : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  obtain ⟨hH_sym, hH_orth, _⟩ := unsatHouseholderMat_props hd
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨?_, ?_, fun r ↦ by dsimp [unsatSVD]; split_ifs <;> positivity, ?_⟩, ?_⟩
  · ext r₁ r₂
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨r₁.1, r₁.2.trans_le (min_le_left _ _)⟩]
    · by_cases hr : r₁ = r₂
      · subst hr; simp [unsatSVD, unsatTopEye]
      · have hval : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h ↦ hr (Fin.ext h)
        simp [unsatSVD, unsatTopEye, hr, hval]
    · intro i _ hi; have hne : (i : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [unsatSVD, unsatTopEye, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext r₁ r₂
    have hmul := congrFun (congrFun hH_orth (Fin.castLE (min_le_right (d ^ 2) d) r₁))
      (Fin.castLE (min_le_right (d ^ 2) d) r₂)
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
    simpa only [unsatSVD, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.castLE_inj]
      using hmul
  · ext i l; rw [Matrix.CompactSVD.eval_apply]
    by_cases hi : (i : ℕ) < d
    · rw [Finset.sum_eq_single ⟨i.1, Nat.lt_min.mpr ⟨i.2, hi⟩⟩]
      · have hsym_il : unsatHouseholderMat d l ⟨i.1, hi⟩ = unsatHouseholderMat d ⟨i.1, hi⟩ l := by
          simpa using congrFun (congrFun hH_sym ⟨i.1, hi⟩) l
        simp only [unsatSVD, unsatTopEye, unsatCexMat, Matrix.of_apply, hi, ↓reduceDIte,
          ↓reduceIte, one_mul, Matrix.submatrix_apply, id_eq]
        change (if (i : ℕ) = 0 then (1 : ℝ) else 1 / (1000 * (d : ℝ))) *
          unsatHouseholderMat d ⟨i.1, hi⟩ l =
          (if (i : ℕ) = 0 then (1 : ℝ) else 1 / (1000 * (d : ℝ))) *
            unsatHouseholderMat d l ⟨i.1, hi⟩
        rw [hsym_il]
      · intro r _ hr; have hne : (i : ℕ) ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
        simp [unsatSVD, unsatTopEye, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [unsatCexMat, Matrix.of_apply, hi, ↓reduceDIte]; symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr_lt : (r : ℕ) < d := r.2.trans_le (min_le_right _ _)
      have hne : (i : ℕ) ≠ (r : ℕ) := by omega
      simp [unsatSVD, unsatTopEye, hne]
  · intro r₁ r₂ hr; dsimp [unsatSVD]
    by_cases hr₁ : (r₁ : ℕ) = 0
    · simp only [hr₁, ↓reduceIte]; split_ifs
      · exact le_rfl
      · exact (div_le_one (by positivity)).mpr (by linarith)
    · have hr₂ : (r₂ : ℕ) ≠ 0 := by omega
      simp [hr₁, hr₂]

private lemma unsatCexMat_props {d : ℕ} (hd : 4 ≤ d) :
    let A := unsatCexMat d
    HasBoundedRowNorms A 1 ∧ A.rank = d ∧
      A.toEuclideanLin.singularValues 0 = 1 ∧
      A.toEuclideanLin.singularValues 1 = 1 / (1000 * (d : ℝ)) ∧
      A.minPosSingularValue = 1 / (1000 * (d : ℝ)) ∧
      ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      truncCondNumber A 1 = 1 ∧
      A.rankCondNumber = 1000 * (d : ℝ) ∧
      ‖A.truncatedSVD 1 - A‖ ^ 2 ≤ 1 / (1000000 * (d : ℝ)) ∧
      ‖A‖ ^ 2 ≤ 9 / 8 ∧
      (∀ l : Fin d, ‖(WithLp.toLp 2 (fun i ↦ A i l) : EuclideanSpace ℝ (Fin (d ^ 2)))‖ ≤
        2 / Real.sqrt (d : ℝ)) ∧
      (∑ l : Fin d, A ⟨0, by nlinarith⟩ l ^ 2 = 1) ∧
      (∀ (i : Fin (d ^ 2)) (l : Fin d), d ≤ (i : ℕ) → A i l = 0) := by
  intro A
  have hd4_real : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_le_sq : d ≤ d ^ 2 := by nlinarith
  have hmin_eq : min (d ^ 2) d = d := Nat.min_eq_right hd_le_sq
  have hthin := isOrderedThinSVD_unsatSVD hd
  obtain ⟨hH_sym, hH_orth, hH_row0⟩ := unsatHouseholderMat_props hd
  have hH_row_sq : ∀ r : Fin d, ∑ l : Fin d, unsatHouseholderMat d r l ^ 2 = 1 := fun r ↦ by
    have h1 := congrFun (congrFun hH_orth r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlr : unsatHouseholderMat d l r = unsatHouseholderMat d r l := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hH_sym r) l
    simp only [Matrix.transpose_apply, hlr, sq]
  have hH_col_sq : ∀ l : Fin d, ∑ r : Fin d, unsatHouseholderMat d r l ^ 2 = 1 := fun l ↦ by
    have h1 := congrFun (congrFun hH_orth l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simpa only [Matrix.transpose_apply, ← sq] using h1
  have hH_abs_le : ∀ r l : Fin d, unsatHouseholderMat d r l ^ 2 ≤ 1 := fun r l ↦
    (Finset.single_le_sum (f := fun k : Fin d ↦ unsatHouseholderMat d k l ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans_eq (hH_col_sq l)
  set δ : ℝ := 1 / (1000 * (d : ℝ))
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hδ_sq_le1 : δ ^ 2 ≤ 1 := by nlinarith
  have hA_row_sq : ∀ i : Fin (d ^ 2), ∑ l : Fin d, A i l ^ 2 =
      if (i : ℕ) < d then (if (i : ℕ) = 0 then 1 else δ ^ 2) else 0 := fun i ↦ by
    by_cases hi : (i : ℕ) < d
    · simp only [A, unsatCexMat, Matrix.of_apply, hi, ↓reduceDIte, mul_pow, ← Finset.mul_sum,
        hH_row_sq ⟨i.1, hi⟩, mul_one]; split_ifs <;> ring
    · simp [A, unsatCexMat, hi]
  have hrow_bound : HasBoundedRowNorms A 1 := by
    rw [hasBoundedRowNorms_iff]
    refine ⟨one_pos, fun i ↦ (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_⟩
    rw [EuclideanSpace.norm_sq_eq]; simp only [Matrix.row_apply, Real.norm_eq_abs, sq_abs]
    rw [hA_row_sq i]; split_ifs <;> linarith
  have hrank : A.rank = d := by
    have hfilt : (Finset.univ.filter fun r : Fin (min (d ^ 2) d) ↦ 0 < (unsatSVD d).s r) =
        Finset.univ := by
      rw [Finset.filter_eq_self]; intro r _; dsimp [unsatSVD]; split_ifs <;> positivity
    rw [← hthin.card_pos_eq_rank, hfilt, Finset.card_univ, Fintype.card_fin, hmin_eq]
  have hs0 : A.toEuclideanLin.singularValues 0 = 1 := by
    simpa [unsatSVD] using (hthin.singularValues_eq ⟨0, by omega⟩).symm
  have hs1 : A.toEuclideanLin.singularValues 1 = δ := by
    simpa [unsatSVD, δ] using (hthin.singularValues_eq ⟨1, by omega⟩).symm
  have hminPos : A.minPosSingularValue = δ := by
    rw [Matrix.minPosSingularValue_def, hrank]
    have hd1_lt : d - 1 < min (d ^ 2) d := by omega
    have hd1_ne : (⟨d - 1, hd1_lt⟩ : Fin (min (d ^ 2) d)).1 ≠ 0 := by dsimp; omega
    simpa [unsatSVD, hd1_ne, δ] using (hthin.singularValues_eq ⟨d - 1, hd1_lt⟩).symm
  have hop : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    simpa [unsatSVD] using (hthin.singularValues_zero_eq_l2_opNorm (by omega)).symm
  have htrunc_cond : truncCondNumber A 1 = 1 := by
    rw [truncCondNumber_def, hop, show (1 - 1 : ℕ) = 0 from rfl, hs0, div_one]
  have hcond : A.rankCondNumber = 1000 * (d : ℝ) := by
    rw [Matrix.rankCondNumber_def]
    open scoped Matrix.Norms.L2Operator in rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    rw [hop, hminPos]; dsimp [δ]; field_simp [hd_pos.ne']
  have htrunc_err : ‖A.truncatedSVD 1 - A‖ ^ 2 ≤ 1 / (1000000 * (d : ℝ)) := by
    rw [norm_sub_rev, Matrix.frobenius_norm_sub_truncatedSVD_sq]
    refine (Finset.sum_le_card_nsmul _ _ (δ ^ 2) fun j hj ↦ ?_).trans ?_
    · have hj1 : (j : ℕ) ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
      have hj_lt : (j : ℕ) < min (d ^ 2) d := by
        have h2 := j.2; simp only [Fintype.card_fin] at h2; omega
      have hval : A.toEuclideanLin.singularValues j = δ := by
        simpa [unsatSVD, hj1, δ] using (hthin.singularValues_eq ⟨j.1, hj_lt⟩).symm
      rw [hval]
    · have hcard : (Finset.univ.filter (fun j :
          Fin (min (Fintype.card (Fin d)) (Fintype.card (Fin (d ^ 2)))) ↦
            1 ≤ (j : ℕ))).card ≤ d :=
        (Finset.card_le_univ _).trans_eq (by simp; omega)
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg δ)).trans_eq ?_
      dsimp [δ]; field_simp [hd_pos.ne']; ring
  let topEmb : Fin d ↪ Fin (d ^ 2) :=
    ⟨fun r ↦ ⟨r.1, r.2.trans_le hd_le_sq⟩, fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsum_lt_d : ∀ c : ℝ, (∑ i : Fin (d ^ 2), if (i : ℕ) < d then c else 0) = (d : ℝ) * c :=
    fun c ↦ by
      have hfilt : (∑ i : Fin (d ^ 2), if (i : ℕ) < d then c else 0) =
          ∑ i ∈ Finset.univ.map topEmb, c := by
        rw [← Finset.sum_filter]; refine congrArg (Finset.sum · (fun _ ↦ c)) ?_
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, topEmb]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
      rw [hfilt, Finset.sum_const, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hsum_eq0 : ∀ c : ℝ, (∑ i : Fin (d ^ 2), if (i : ℕ) = 0 then c else 0) = c := fun c ↦ by
    rw [Finset.sum_eq_single ⟨0, by nlinarith⟩]
    · simp
    · intro i _ hi; have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdδ : (d : ℝ) * δ ^ 2 = 1 / (1000000 * (d : ℝ)) := by
    dsimp [δ]; field_simp [hd_pos.ne']; ring
  have hfrob : ‖A‖ ^ 2 ≤ 9 / 8 := by
    rw [frobenius_sq_eq_sum_sq]; simp_rw [hA_row_sq]
    refine (Finset.sum_le_sum (g := fun i : Fin (d ^ 2) ↦
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) + (if (i : ℕ) < d then δ ^ 2 else 0))
      fun i _ ↦ by split_ifs <;> linarith [sq_nonneg δ]).trans ?_
    rw [Finset.sum_add_distrib, hsum_eq0 1, hsum_lt_d (δ ^ 2), hdδ]
    have hdδ_le : 1 / (1000000 * (d : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hcol_bound : ∀ l : Fin d,
      ‖(WithLp.toLp 2 (fun i ↦ A i l) : EuclideanSpace ℝ (Fin (d ^ 2)))‖ ≤
        2 / Real.sqrt (d : ℝ) := fun l ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt hd_pos.le]
    have hpt : ∀ i : Fin (d ^ 2), ‖A i l‖ ^ 2 ≤
        (if (i : ℕ) = 0 then 1 / (d : ℝ) else 0) + (if (i : ℕ) < d then δ ^ 2 else 0) := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hi : (i : ℕ) < d
      · by_cases hi0 : (i : ℕ) = 0
        · have h0d : 0 < d := by omega
          have hA0 : A i l = 1 / Real.sqrt (d : ℝ) := by
            simp only [A, unsatCexMat, Matrix.of_apply, hi0, h0d, ↓reduceDIte, ↓reduceIte,
              hH_row0 l, one_mul]
          simp only [hA0, hi0, h0d, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt hd_pos.le]
          linarith [sq_nonneg δ]
        · have hAi : A i l = δ * unsatHouseholderMat d ⟨i.1, hi⟩ l := by
            simp only [A, unsatCexMat, Matrix.of_apply, hi, ↓reduceDIte, hi0, ↓reduceIte, δ]
          simp only [hAi, hi0, hi, ↓reduceIte, zero_add, mul_pow]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hH_abs_le ⟨i.1, hi⟩ l) (sq_nonneg δ)
      · have hAi : A i l = 0 := by
          simp only [A, unsatCexMat, Matrix.of_apply, hi, ↓reduceDIte]
        have hi0 : (i : ℕ) ≠ 0 := by omega
        simp [hAi, hi, hi0]
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
    rw [Finset.sum_add_distrib, hsum_eq0 (1 / (d : ℝ)), hsum_lt_d (δ ^ 2), hdδ]
    have hle3 : 1 / (1000000 * (d : ℝ)) ≤ 3 / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hd_pos]; linarith
    have hsum4 : 1 / (d : ℝ) + 3 / (d : ℝ) = (2 : ℝ) ^ 2 / (d : ℝ) := by ring
    linarith
  have hrow0 : ∑ l : Fin d, A ⟨0, by nlinarith⟩ l ^ 2 = 1 := by
    have h0d : ((⟨0, by nlinarith⟩ : Fin (d ^ 2)) : ℕ) < d := by dsimp; omega
    rw [hA_row_sq]; simp [h0d]
  have hzero_bot : ∀ (i : Fin (d ^ 2)) (l : Fin d), d ≤ (i : ℕ) → A i l = 0 := fun i l hdi ↦ by
    have hnot : ¬(i : ℕ) < d := by omega
    simp [A, unsatCexMat, hnot]
  exact ⟨hrow_bound, hrank, hs0, hs1, hminPos, hop, htrunc_cond, hcond, htrunc_err, hfrob,
    hcol_bound, hrow0, hzero_bot⟩

/-! ### 3. Parameter asymptotics, bit-budget dominance, and zero-row Gram concentration -/

private lemma unsatCex_param_and_bit_bounds {C : ℝ} (hC : 0 < C) {d : ℕ}
    (hd₀ : 60000000 ≤ d) (hdC : 2 * C ≤ Real.sqrt (d : ℝ)) :
    let n : ℕ := d ^ 2
    let A := unsatCexMat d
    let ε : ℝ := 1 / 50
    let R_Q := lplrFirstDynamicRange 1 n 3 ε
    let R_Q' := 2 * lplrPaperKappa A 1 3 1 ε /
      (Real.sqrt (sketchAspectRatio d 3) - 1 - lplrTailParam n 3 1 ε)
    let b₁ := Real.logb 2 (2 * (1 : ℝ) * truncCondNumber A 1 * Real.sqrt (2 * (n : ℝ)) /
      Real.sqrt (ε * (sketchAspectRatio d 3 - 1 - 1 / ((3 : ℕ) : ℝ))) *
      Real.sqrt (Real.log (16 * (1 : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε)) + 1)
    let B : ℕ := ⌈b₁⌉₊
    0 < R_Q ∧ 1 ≤ B ∧
      max b₁ (lplrPaperBitBudgetB2 C A 1 3 1 ε) ≤ (B : ℝ) ∧
      0 < Real.sqrt (sketchAspectRatio d 3) - 1 - lplrTailParam n 3 1 ε ∧
      0 < 1 - (A.toEuclideanLin.singularValues 1 / A.toEuclideanLin.singularValues 0) *
        ((Real.sqrt (sketchAspectRatio d 3) + 1 + lplrTailParam n 3 1 ε) /
          (Real.sqrt (sketchAspectRatio d 3) - 1 - lplrTailParam n 3 1 ε)) ∧
      3 / Real.sqrt (d : ℝ) ≤ R_Q' ∧
      quantStep R_Q B ≤ 1 / 100 ∧
      800 ≤ ((n - d : ℕ) : ℝ) * (quantStep R_Q B ^ 2 / 4) := by
  intro n A ε R_Q R_Q' b₁ B
  have hd4 : 4 ≤ d := by omega
  obtain ⟨_, _, hs0, hs1, _, _, htrunc_cond, hcond, _, _, _, _, _⟩ := unsatCexMat_props hd4
  have hd_real : (60000000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₀
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ d)
  have hd_mul_sq : (d : ℝ) * 60000000 ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast (show d * 60000000 ≤ d ^ 2 by rw [sq]; exact Nat.mul_le_mul_left d hd₀)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_d_ge : (7000 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  set γ := sketchAspectRatio d 3
  have hγ_eq : γ = (d : ℝ) / 3 := sketchAspectRatio_def d 3
  have hsqrt_γ_ge : (4000 : ℝ) ≤ Real.sqrt γ :=
    Real.le_sqrt_of_sq_le (by rw [hγ_eq]; linarith)
  set t := lplrTailParam n 3 1 ε
  have hn_cast : (n : ℝ) = (d : ℝ) ^ 2 := by dsimp [n]; push_cast; rfl
  have ht_le : t ≤ (1 / 6) * Real.sqrt γ := by
    set y := Real.sqrt (40 * (d : ℝ))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hy4 : y ^ 4 = 32 * (n : ℝ) * (1 : ℝ) ^ 2 / ε := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity), hn_cast]
      dsimp [ε]; ring
    have hy_le : y ≤ 7 * Real.sqrt (d : ℝ) := by
      dsimp [y]; rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
    have hlog_le : Real.log (32 * (n : ℝ) * (1 : ℝ) ^ 2 / ε) ≤ 28 * Real.sqrt (d : ℝ) := by
      rw [← hy4, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hy_pos]
    refine (sq_le_sq₀ (lplrTailParam_nonneg n 3 1 ε) (by positivity)).mp ?_
    rw [lplrTailParam_def, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two
      (Real.log_nonneg (by rw [hn_cast]; dsimp [ε]; linarith only [hd2_ge1]))) (by norm_num)),
      mul_pow, Real.sq_sqrt (by rw [hγ_eq]; positivity), hγ_eq]
    have hd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    have hmul_sd : 7000 * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      simpa only [hd_sq] using mul_le_mul_of_nonneg_right hsqrt_d_ge hsqrt_d_pos.le
    linarith only [hlog_le, hmul_sd]
  have ht_nn : 0 ≤ t := lplrTailParam_nonneg n 3 1 ε
  have hden_ge : (3 / 4) * Real.sqrt γ ≤ Real.sqrt γ - 1 - t := by linarith
  have hden_pos : 0 < Real.sqrt γ - 1 - t := by linarith
  have hden_le : Real.sqrt γ - 1 - t ≤ Real.sqrt γ := by linarith
  have hrat_le : (Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  have hrat_nn : 0 ≤ (Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t) :=
    div_nonneg (by linarith) hden_pos.le
  have hrat2_le : (Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t) ≤ 2 := by
    have ht2 : t / Real.sqrt 2 ≤ t := div_le_self ht_nn (Real.le_sqrt_of_sq_le (by norm_num))
    rw [div_le_iff₀ hden_pos]; linarith
  have hrat2_nn : 0 ≤ (Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t) :=
    div_nonneg (by positivity) hden_pos.le
  have h1sub_ge : (999 : ℝ) / 1000 ≤
      1 - (A.toEuclideanLin.singularValues 1 / A.toEuclideanLin.singularValues 0) *
        ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)) := by
    rw [hs1, hs0, div_one]
    have hδ_le : 1 / (1000 * (d : ℝ)) ≤ (1 : ℝ) / 2000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hprod := mul_le_mul hδ_le hrat_le hrat_nn (by norm_num)
    linarith only [hprod]
  have h1sub_le1 : 1 - (A.toEuclideanLin.singularValues 1 / A.toEuclideanLin.singularValues 0) *
      ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)) ≤ 1 := by
    rw [hs1, hs0, div_one]
    have hnn := mul_nonneg (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 1000 * d)) hrat_nn
    linarith only [hnn]
  have hκ_ge1 : 1 ≤ lplrPaperKappa A 1 3 1 ε := by
    rw [lplrPaperKappa_def, le_min_iff, hcond, htrunc_cond, show (1 - 1 : ℕ) = 0 from rfl]
    refine ⟨by linarith, (one_le_div (by linarith)).mpr h1sub_le1⟩
  have hRQ'_ge : 3 / Real.sqrt (d : ℝ) ≤ R_Q' := by
    have hstep1 : 2 / Real.sqrt γ ≤ R_Q' := by
      dsimp only [R_Q']
      refine (div_le_div_iff₀ (by positivity) hden_pos).mpr ?_
      have h1 : 1 * (Real.sqrt γ - 1 - t) ≤ lplrPaperKappa A 1 3 1 ε * Real.sqrt γ :=
        mul_le_mul hκ_ge1 hden_le hden_pos.le (by linarith)
      linarith only [h1]
    refine le_trans ?_ hstep1
    rw [hγ_eq, div_le_div_iff₀ hsqrt_d_pos (Real.sqrt_pos.mpr (by positivity))]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le]; linarith
  set L₁ := 16 * (1 : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε
  have hL₁_eq : L₁ = 2400 * (d : ℝ) ^ 4 := by dsimp [L₁, ε]; rw [hn_cast]; ring
  have hd4_pow : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ d)
  have hL₁_gt3 : (3 : ℝ) < L₁ := by rw [hL₁_eq]; linarith
  have hlogL₁_gt1 : 1 < Real.log L₁ := by
    have hexp1 : Real.exp 1 < L₁ := Real.exp_one_lt_three.trans hL₁_gt3
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlogL₁_pos : 0 < Real.log L₁ := zero_lt_one.trans hlogL₁_gt1
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log L₁) := Real.sqrt_pos.mpr hlogL₁_pos
  have hRQ_pos : 0 < R_Q := lplrFirstDynamicRange_pos one_pos (by decide) (by dsimp [ε]; norm_num)
    (by
      have hgt1 : (1 : ℝ) < L₁ := by linarith
      exact (one_lt_div (by dsimp [ε]; norm_num)).mp hgt1)
  set P₁ := 2 * (1 : ℝ) * truncCondNumber A 1 * Real.sqrt (2 * (n : ℝ)) /
    Real.sqrt (ε * (γ - 1 - 1 / ((3 : ℕ) : ℝ))) * Real.sqrt (Real.log L₁)
  have hεγ_lo : (d : ℝ) / 300 ≤ ε * (γ - 1 - 1 / ((3 : ℕ) : ℝ)) := by
    rw [hγ_eq]; dsimp [ε]; linarith
  have hεγ_hi : ε * (γ - 1 - 1 / ((3 : ℕ) : ℝ)) ≤ (d : ℝ) / 150 := by
    rw [hγ_eq]; dsimp [ε]; linarith
  have hεγ_pos : 0 < ε * (γ - 1 - 1 / ((3 : ℕ) : ℝ)) := by linarith
  have hP₁_lo : 34 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log L₁) ≤ P₁ := by
    dsimp only [P₁]; rw [htrunc_cond]; simp only [mul_one]
    refine mul_le_mul_of_nonneg_right ?_ hsqrt_log_pos.le
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hεγ_pos)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hεγ_pos.le,
      Real.sq_sqrt (by positivity), hn_cast]
    have h1 := mul_le_mul_of_nonneg_left hεγ_hi (by positivity : 0 ≤ (34 : ℝ) ^ 2 * d)
    have h2 : (34 : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) / 150) = (1156 / 150) * (d : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hd2_ge1]
  have hP₁_hi : P₁ ≤ 50 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log L₁) := by
    dsimp only [P₁]; rw [htrunc_cond]; simp only [mul_one]
    refine mul_le_mul_of_nonneg_right ?_ hsqrt_log_pos.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hεγ_pos)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd_pos.le,
      Real.sq_sqrt hεγ_pos.le, hn_cast]
    have h1 := mul_le_mul_of_nonneg_left hεγ_lo (by positivity : 0 ≤ (50 : ℝ) ^ 2 * d)
    have h2 : (50 : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) / 300) = (2500 / 300) * (d : ℝ) ^ 2 := by ring
    linarith only [h1, h2, hd2_ge1]
  have hb₁_eq : b₁ = Real.logb 2 (P₁ + 1) := rfl
  have hb₂_le_b₁ : lplrPaperBitBudgetB2 C A 1 3 1 ε ≤ b₁ := by
    rw [lplrPaperBitBudgetB2_def, hb₁_eq]
    set μ_den := max A.minPosSingularValue
      (A.toEuclideanLin.singularValues (1 - 1) -
        A.toEuclideanLin.singularValues 1 * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)))
    have hμ_ge : (1 : ℝ) / 2 ≤ μ_den := by
      refine le_trans ?_ (le_max_right _ _)
      change (1 : ℝ) / 2 ≤ A.toEuclideanLin.singularValues 0 -
        A.toEuclideanLin.singularValues 1 * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t))
      rw [hs0] at h1sub_ge ⊢; rw [div_one] at h1sub_ge; linarith
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hden_μ : (1 : ℝ) / 4 ≤ μ_den * Real.log 2 := by
      simpa only [show (1 : ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num] using
        mul_le_mul hμ_ge hlog2_gt.le (by norm_num) (by linarith)
    have h4C : 4 * C * (1 : ℝ) / (μ_den * Real.log 2) ≤ 16 * C := by
      rw [div_le_iff₀ (by linarith)]
      have hc := mul_le_mul_of_nonneg_left hden_μ (by positivity : 0 ≤ 16 * C)
      linarith only [hc]
    have hsqrt2_log : Real.sqrt (2 * Real.log L₁) ≤ 2 * Real.sqrt (Real.log L₁) := by
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) hsqrt_log_pos.le
    set P₂ := 4 * C * (1 : ℝ) / (μ_den * Real.log 2) *
      ((Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t)) *
      Real.sqrt (2 * Real.log L₁)
    have hP₂_le : P₂ ≤ 64 * C * Real.sqrt (Real.log L₁) := by
      have h1 : 4 * C * (1 : ℝ) / (μ_den * Real.log 2) *
          ((Real.sqrt γ + 1 + t / Real.sqrt 2) / (Real.sqrt γ - 1 - t)) ≤ 32 * C := by
        simpa only [show 32 * C = (16 * C) * 2 by ring] using
          mul_le_mul h4C hrat2_le hrat2_nn (by positivity)
      have h2 := mul_le_mul h1 hsqrt2_log (Real.sqrt_nonneg _) (by positivity)
      linarith only [h2]
    have hP₂_le_P₁ : P₂ ≤ P₁ :=
      hP₂_le.trans ((mul_le_mul_of_nonneg_right (by linarith) hsqrt_log_pos.le).trans hP₁_lo)
    change Real.logb 2 (P₂ + 1) ≤ Real.logb 2 (P₁ + 1)
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hP₂_le_P₁])
  have hlo_num : 34 * 7000 * Real.sqrt (Real.log L₁) ≤ P₁ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hsqrt_d_ge]) hsqrt_log_pos.le).trans hP₁_lo
  have hP₁_gt1 : 1 < P₁ := by
    have h1 : 1 ≤ Real.sqrt (Real.log L₁) := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [h1, hlo_num]
  have hb₁_gt1 : 1 < b₁ := by
    rw [hb₁_eq]
    conv_lhs => rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith only [hP₁_gt1])
  have hB1 : 1 ≤ B :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using zero_lt_one.trans hb₁_gt1))
  have hb₁_le_B : b₁ ≤ (B : ℝ) := Nat.le_ceil b₁
  have h2B_lo : P₁ ≤ (2 : ℝ) ^ B - 1 := by
    have hb₁_P₁ : Real.logb 2 (P₁ + 1) ≤ (B : ℝ) := hb₁_eq ▸ hb₁_le_B
    have hpow :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith only [hP₁_gt1])).mp hb₁_P₁
    rw [Real.rpow_natCast] at hpow; linarith only [hpow]
  have h2B_hi : (2 : ℝ) ^ B - 1 ≤ 150 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log L₁) := by
    have hB_lt : (B : ℝ) ≤ b₁ + 1 := (Nat.ceil_lt_add_one (by linarith only [hb₁_gt1])).le
    have hrpow : (2 : ℝ) ^ (B : ℝ) ≤ (2 : ℝ) ^ (b₁ + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hB_lt
    rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_one, hb₁_eq,
      Real.rpow_logb two_pos (by norm_num) (by linarith only [hP₁_gt1])] at hrpow
    linarith only [hrpow, hP₁_hi, hP₁_gt1]
  have h2B_pos : 0 < (2 : ℝ) ^ B - 1 := two_pow_sub_one_pos hB1
  have hΔ_le : quantStep R_Q B ≤ 1 / 100 := by
    have h2RQ : 2 * R_Q ≤ 2 * Real.sqrt (Real.log L₁) := by
      dsimp only [R_Q]; rw [lplrFirstDynamicRange_def, one_mul]
      have hdiv3 : 2 * Real.log (16 * (1 : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε) /
          ((3 : ℕ) : ℝ) ≤ Real.log L₁ := by
        change 2 * Real.log L₁ / ((3 : ℕ) : ℝ) ≤ Real.log L₁
        norm_num; linarith only [hlogL₁_pos]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv3) zero_le_two
    rw [quantStep_def, div_le_iff₀ h2B_pos]
    linarith only [h2RQ, hlo_num, h2B_lo, hsqrt_log_pos]
  have hα_ge : 800 ≤ ((n - d : ℕ) : ℝ) * (quantStep R_Q B ^ 2 / 4) := by
    rw [quantStep_sq_div_four]
    have hRQ_sq : R_Q ^ 2 = 2 * Real.log L₁ / 3 := by
      dsimp only [R_Q]; rw [lplrFirstDynamicRange_def, one_mul, Real.sq_sqrt (by positivity)]
      change 2 * Real.log L₁ / ((3 : ℕ) : ℝ) = 2 * Real.log L₁ / 3
      norm_num
    have hden_sq : ((2 : ℝ) ^ B - 1) ^ 2 ≤ 22500 * (d : ℝ) * Real.log L₁ := by
      refine (pow_le_pow_left₀ h2B_pos.le h2B_hi 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hlogL₁_pos.le]; ring
    have hstep_sq : 1 / (33750 * (d : ℝ)) ≤ R_Q ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
      rw [hRQ_sq, div_le_div_iff₀ (by positivity) (pow_pos h2B_pos 2)]
      have h1 := mul_le_mul_of_nonneg_left hden_sq zero_le_two
      linarith only [h1]
    have hd_le_n : d ≤ n := by
      dsimp [n]; rw [sq]; exact le_trans (by omega : d ≤ d * 4) (Nat.mul_le_mul_left d hd4)
    have hnd_ge : (d : ℝ) ^ 2 / 2 ≤ ((n - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd_le_n, hn_cast]; linarith only [hd_real, hd_mul_sq]
    calc (800 : ℝ) ≤ ((d : ℝ) ^ 2 / 2) * (1 / (33750 * (d : ℝ))) := by
          field_simp [hd_pos.ne']; linarith
      _ ≤ ((n - d : ℕ) : ℝ) * (R_Q ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2) :=
          mul_le_mul hnd_ge hstep_sq (by positivity) (by positivity)
  exact ⟨hRQ_pos, hB1, max_le hb₁_le_B (hb₂_le_b₁.trans hb₁_le_B), hden_pos, by linarith,
    hRQ'_ge, hΔ_le, hα_ge⟩

private lemma zero_rows_minSingularValue_prob {n d B : ℕ} {R_Q : ℝ} (hdn : d < n)
    (hN : 2400 ≤ n - d) (hRQ : 0 < R_Q) (hB : 1 ≤ B) :
    let α := ((n - d : ℕ) : ℝ) * (quantStep R_Q B ^ 2 / 4)
    ∃ G_U : Set (Matrix (Fin n) (Fin 3) ℝ), MeasurableSet G_U ∧
      (matrixDitherMeasure n 3).real G_Uᶜ ≤ 1 / 50 ∧
      ∀ {A : Matrix (Fin n) (Fin d) ℝ}, (∀ (i : Fin n) (l : Fin d), d ≤ (i : ℕ) → A i l = 0) →
        ∀ (S : Matrix (Fin d) (Fin 3) ℝ) (U₁ : Matrix (Fin n) (Fin 3) ℝ), U₁ ∈ G_U →
          Real.sqrt (α / 2) ≤ (ditheredMatrixQuant R_Q B (A * S) U₁).minSingularValue := by
  intro α
  set N := n - d
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set v := quantStep R_Q B ^ 2 / 4
  have hv_pos : 0 < v := by dsimp [v]; positivity [quantStep_pos hRQ hB]
  have hα_pos : 0 < α := mul_pos hN_pos hv_pos
  let emb : Fin N ↪ Fin n :=
    ⟨fun k ↦ ⟨d + k.1, by omega⟩,
      fun k₁ k₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let Z : Fin n × Fin 3 → Matrix (Fin n) (Fin 3) ℝ → ℝ :=
    fun p U₁ ↦ ditheredScalarQuant R_Q B 0 (U₁ p.1 p.2)
  have hZ_meas : ∀ p, Measurable (Z p) := fun p ↦
    (measurable_ditheredScalarQuant_right R_Q B 0).comp Matrix.measurable_apply
  have hZ_indep : iIndepFun Z (matrixDitherMeasure n 3) := by
    rw [show Z = fun p ↦ (ditheredScalarQuant R_Q B 0) ∘
        (fun U₁ : Matrix (Fin n) (Fin 3) ℝ ↦ U₁ p.1 p.2) by rfl]
    exact (iIndepFun_apply_matrixDitherMeasure n 3).comp _
      (fun _ ↦ measurable_ditheredScalarQuant_right R_Q B 0)
  have hZ_sq : ∀ p U₁, (Z p U₁) ^ 2 = v := fun p U₁ ↦ ditheredScalarQuant_zero_sq hRQ hB _
  have hZ_abs : ∀ p U₁, |Z p U₁| ≤ quantStep R_Q B := fun p U₁ ↦ by
    simpa [Z] using
      (ditheredScalarQuant_mem_Icc_and_abs_sub_le (x := 0) (u := U₁ p.1 p.2)
        hRQ hB (by simpa using hRQ.le)).2
  have hZ_mean : ∀ p, ∫ U₁, Z p U₁ ∂matrixDitherMeasure n 3 = 0 := fun p ↦ by
    simpa [Z] using integral_ditheredMatrixQuant_sub_apply hRQ hB
      (X := (0 : Matrix (Fin n) (Fin 3) ℝ)) (by simpa using hRQ.le) p.1 p.2
  let L_bot : Matrix (Fin n) (Fin 3) ℝ → Matrix (Fin N) (Fin 3) ℝ :=
    fun U₁ ↦ Matrix.of fun k j ↦ Z (emb k, j) U₁
  let M_err : Matrix (Fin n) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun U₁ ↦ (L_bot U₁)ᵀ * L_bot U₁ - α • 1
  have hm_M : ∀ j₁ j₂ : Fin 3, Measurable fun U₁ ↦ M_err U₁ j₁ j₂ := fun j₁ j₂ ↦ by
    simp only [M_err, L_bot, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun k _ ↦ (hZ_meas _).mul (hZ_meas _)).sub measurable_const
  have hm_frob : Measurable fun U₁ ↦ ‖M_err U₁‖ ^ 2 := by
    simp_rw [frobenius_sq_eq_sum_sq]
    exact Finset.measurable_sum _ fun j₁ _ ↦ Finset.measurable_sum _ fun j₂ _ ↦
      (hm_M j₁ j₂).pow_const 2
  have hM_diag : ∀ U₁ (j : Fin 3), M_err U₁ j j = 0 := fun U₁ j ↦ by
    simp only [M_err, L_bot, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← sq, hZ_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sub_self α
  have hM_off_int_le : ∀ j₁ j₂ : Fin 3,
      Integrable (fun U₁ ↦ (M_err U₁ j₁ j₂) ^ 2) (matrixDitherMeasure n 3) ∧
        ∫ U₁, (M_err U₁ j₁ j₂) ^ 2 ∂matrixDitherMeasure n 3 ≤ (N : ℝ) * v ^ 2 := by
    intro j₁ j₂
    have hint_cell : Integrable (fun U₁ ↦ (M_err U₁ j₁ j₂) ^ 2) (matrixDitherMeasure n 3) := by
      refine Integrable.of_bound ((hm_M j₁ j₂).pow_const 2).aestronglyMeasurable
        (((N : ℝ) * quantStep R_Q B ^ 2 + α) ^ 2) (Eventually.of_forall fun U₁ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [M_err, L_bot, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (quantStep R_Q B ^ 2) fun k _ ↦ ?_).trans_eq
          (by simp [nsmul_eq_mul])
        rw [abs_mul, sq]
        exact mul_le_mul (hZ_abs _ U₁) (hZ_abs _ U₁) (abs_nonneg _) (quantStep_pos hRQ hB).le
      · rw [abs_mul, abs_of_pos hα_pos, Matrix.one_apply]; split_ifs <;> simp [hα_pos.le]
    refine ⟨hint_cell, ?_⟩
    by_cases hj : j₁ = j₂
    · subst hj; simp_rw [hM_diag, zero_pow two_ne_zero, integral_zero]; positivity
    · have hoff_eq : ∀ U₁, (M_err U₁ j₁ j₂) ^ 2 = ∑ k₁ : Fin N, ∑ k₂ : Fin N,
          (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
            (Z (emb k₂, j₁) U₁ * Z (emb k₂, j₂) U₁) := fun U₁ ↦ by
        simp only [M_err, L_bot, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_ne hj, smul_eq_mul, mul_zero,
          sub_zero, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have hint_term : ∀ k₁ k₂ : Fin N, Integrable (fun U₁ ↦
          (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
            (Z (emb k₂, j₁) U₁ * Z (emb k₂, j₂) U₁)) (matrixDitherMeasure n 3) := fun k₁ k₂ ↦ by
        refine Integrable.of_bound (((hZ_meas _).mul (hZ_meas _)).mul
          ((hZ_meas _).mul (hZ_meas _))).aestronglyMeasurable (v ^ 2)
          (Eventually.of_forall fun U₁ ↦ ?_)
        have hsq4 : ((Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
            (Z (emb k₂, j₁) U₁ * Z (emb k₂, j₂) U₁)) ^ 2 = (v ^ 2) ^ 2 := by
          calc _ = (Z (emb k₁, j₁) U₁) ^ 2 * (Z (emb k₁, j₂) U₁) ^ 2 *
                ((Z (emb k₂, j₁) U₁) ^ 2 * (Z (emb k₂, j₂) U₁) ^ 2) := by ring
            _ = (v ^ 2) ^ 2 := by rw [hZ_sq, hZ_sq, hZ_sq, hZ_sq]; ring
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs, hsq4])
      simp_rw [hoff_eq]
      rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint_term k₁ k₂]
      have hrow_int : ∀ k₁ : Fin N, (∑ k₂ : Fin N, ∫ U₁,
          (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
            (Z (emb k₂, j₁) U₁ * Z (emb k₂, j₂) U₁) ∂matrixDitherMeasure n 3) = v ^ 2 := by
        intro k₁
        rw [Finset.sum_eq_single k₁]
        · have heq : (fun U₁ ↦ (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
              (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁)) = fun _ ↦ v ^ 2 := by
            ext U₁
            calc _ = (Z (emb k₁, j₁) U₁) ^ 2 * (Z (emb k₁, j₂) U₁) ^ 2 := by ring
              _ = v ^ 2 := by rw [hZ_sq, hZ_sq, sq]
          rw [heq, integral_const, probReal_univ, one_smul]
        · intro k₂ _ hk₂
          have hemb_ne : emb k₁ ≠ emb k₂ := fun h ↦ hk₂.symm (emb.injective h)
          let p₀ : Fin n × Fin 3 := (emb k₁, j₁)
          let p₁ : Fin n × Fin 3 := (emb k₁, j₂)
          let p₂ : Fin n × Fin 3 := (emb k₂, j₁)
          let p₃ : Fin n × Fin 3 := (emb k₂, j₂)
          let s : Finset (Fin n × Fin 3) := {p₁, p₂, p₃}
          have hp₀_notMem : p₀ ∉ s := by
            simp only [s, Finset.mem_insert, Finset.mem_singleton, p₀, p₁, p₂, p₃, Prod.mk.injEq]
            tauto
          have hp₁_notMem : p₁ ∉ ({p₂, p₃} : Finset (Fin n × Fin 3)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, p₁, p₂, p₃, Prod.mk.injEq]
            tauto
          have hp₂_ne : p₂ ≠ p₃ := fun h ↦ hj (congrArg Prod.snd h)
          have hprod_eq : ∀ U₁, (Z (emb k₁, j₁) U₁ * Z (emb k₁, j₂) U₁) *
              (Z (emb k₂, j₁) U₁ * Z (emb k₂, j₂) U₁) =
                (∏ p ∈ s, Z p) U₁ * Z p₀ U₁ := fun U₁ ↦ by
            rw [Finset.prod_apply]
            dsimp only [s]
            rw [Finset.prod_insert hp₁_notMem, Finset.prod_pair hp₂_ne]
            dsimp only [p₀, p₁, p₂, p₃]; ring
          simp_rw [hprod_eq]
          have hind := hZ_indep.indepFun_finsetProd_of_notMem hZ_meas hp₀_notMem
          have hm_s : Measurable (∏ p ∈ s, Z p) := by
            rw [show (∏ p ∈ s, Z p) = fun U₁ ↦ ∏ p ∈ s, Z p U₁ by ext U₁; simp]
            exact Finset.measurable_prod s fun p _ ↦ hZ_meas p
          rw [hind.integral_fun_mul_eq_mul_integral hm_s.aestronglyMeasurable
            (hZ_meas p₀).aestronglyMeasurable, hZ_mean p₀, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₁) h
      refine (le_of_eq ?_)
      simp_rw [integral_finsetSum _ fun k₂ _ ↦ hint_term _ k₂, hrow_int, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let G_U : Set (Matrix (Fin n) (Fin 3) ℝ) := {U₁ | ‖M_err U₁‖ ^ 2 < (α / 2) ^ 2}
  have hGU_meas : MeasurableSet G_U := measurableSet_lt hm_frob measurable_const
  have hint_frob : Integrable (fun U₁ ↦ ‖M_err U₁‖ ^ 2) (matrixDitherMeasure n 3) := by
    simp_rw [frobenius_sq_eq_sum_sq]
    exact integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
      (hM_off_int_le j₁ j₂).1
  have hfrob_exp_le : ∫ U₁, ‖M_err U₁‖ ^ 2 ∂matrixDitherMeasure n 3 ≤ 9 * ((N : ℝ) * v ^ 2) := by
    simp_rw [frobenius_sq_eq_sum_sq]
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ (hM_off_int_le j₁ j₂).1]
    refine (Finset.sum_le_card_nsmul _ _ (3 * ((N : ℝ) * v ^ 2)) fun j₁ _ ↦ ?_).trans_eq
      (by simp [nsmul_eq_mul]; ring)
    rw [integral_finsetSum _ fun j₂ _ ↦ (hM_off_int_le j₁ j₂).1]
    exact (Finset.sum_le_card_nsmul _ _ ((N : ℝ) * v ^ 2) fun j₂ _ ↦
      (hM_off_int_le j₁ j₂).2).trans_eq (by simp [nsmul_eq_mul])
  have hcompl_prob : (matrixDitherMeasure n 3).real G_Uᶜ ≤ 1 / 50 := by
    have hcompl_eq : G_Uᶜ = {U₁ | (α / 2) ^ 2 ≤ ‖M_err U₁‖ ^ 2} := by ext U₁; simp [G_U]
    rw [hcompl_eq]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun U₁ ↦ sq_nonneg ‖M_err U₁‖) hint_frob ((α / 2) ^ 2)
    change (α / 2) ^ 2 * (matrixDitherMeasure n 3).real {U₁ | (α / 2) ^ 2 ≤ ‖M_err U₁‖ ^ 2} ≤ _
      at hmarkov
    have hle9 := hmarkov.trans hfrob_exp_le
    have hα_sq : (α / 2) ^ 2 = (N : ℝ) ^ 2 * v ^ 2 / 4 := by dsimp [α, N]; ring
    rw [hα_sq] at hle9
    have hN_ge : (2400 : ℝ) ≤ N := by exact_mod_cast hN
    have hv2_pos : 0 < v ^ 2 := pow_pos hv_pos 2
    have h1 : (N : ℝ) ^ 2 * (matrixDitherMeasure n 3).real {U₁ | (α / 2) ^ 2 ≤ ‖M_err U₁‖ ^ 2} ≤
        36 * (N : ℝ) := by
      have hmul : ((N : ℝ) ^ 2 *
          (matrixDitherMeasure n 3).real {U₁ | (α / 2) ^ 2 ≤ ‖M_err U₁‖ ^ 2}) * (v ^ 2 / 4) ≤
          (36 * (N : ℝ)) * (v ^ 2 / 4) := by linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    have h2 : (N : ℝ) * (matrixDitherMeasure n 3).real {U₁ | (α / 2) ^ 2 ≤ ‖M_err U₁‖ ^ 2} ≤ 36 :=
      le_of_mul_le_mul_left (by nlinarith) hN_pos
    have h50 : 36 ≤ (N : ℝ) * (1 / 50) := by linarith
    exact le_of_mul_le_mul_left (h2.trans h50) hN_pos
  refine ⟨G_U, hGU_meas, hcompl_prob, ?_⟩
  intro A hA_zero S U₁ hU₁
  have hM_norm : ‖M_err U₁‖ ≤ α / 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_lt hU₁)
  set L := ditheredMatrixQuant R_Q B (A * S) U₁
  have hL_bot_eq : ∀ (k : Fin N) (j : Fin 3), L (emb k) j = L_bot U₁ k j := fun k j ↦ by
    have hAS0 : (A * S) (emb k) j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hA_zero (emb k) l (Nat.le_add_right d k.1), zero_mul]
    simp [L, L_bot, Z, hAS0]
  let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ⟨2, by rw [finrank_euclideanSpace, Fintype.card_fin]; decide⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) := L.toEuclideanLin.rightSingularBasis k₀
  have hv₀_norm : ‖v₀‖ = 1 := L.toEuclideanLin.rightSingularBasis.norm_eq_one k₀
  have hv₀_app : ‖L.toEuclideanLin v₀‖ = L.minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact L.toEuclideanLin.norm_apply_rightSingularBasis k₀
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) L.minSingularValue_nonneg).mp ?_
  rw [Real.sq_sqrt (by positivity), ← hv₀_app, EuclideanSpace.norm_sq_eq]
  have hsub_sum : ∑ k : Fin N, ‖(L_bot U₁ *ᵥ v₀.ofLp) k‖ ^ 2 ≤
      ∑ i : Fin n, ‖(L.toEuclideanLin v₀).ofLp i‖ ^ 2 := by
    have hmap : ∑ k : Fin N, ‖(L.toEuclideanLin v₀).ofLp (emb k)‖ ^ 2 ≤
        ∑ i : Fin n, ‖(L.toEuclideanLin v₀).ofLp i‖ ^ 2 := by
      rw [← Finset.sum_map Finset.univ emb (fun i ↦ ‖(L.toEuclideanLin v₀).ofLp i‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    refine le_trans (le_of_eq ?_) hmap
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hL_bot_eq k j]
  have hgram : ∑ k : Fin N, ‖(L_bot U₁ *ᵥ v₀.ofLp) k‖ ^ 2 =
      α + v₀.ofLp ⬝ᵥ (M_err U₁ *ᵥ v₀.ofLp) := by
    have h1 : ∑ k : Fin N, ‖(L_bot U₁ *ᵥ v₀.ofLp) k‖ ^ 2 =
        v₀.ofLp ⬝ᵥ (((L_bot U₁)ᵀ * L_bot U₁) *ᵥ v₀.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq]
    have h2 : (L_bot U₁)ᵀ * L_bot U₁ = α • 1 + M_err U₁ := by simp [M_err]
    have hv₀_sq : v₀.ofLp ⬝ᵥ v₀.ofLp = 1 := by
      have hsq := congrArg (· ^ 2) hv₀_norm
      rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [dotProduct, sq] using hsq
    rw [h1, h2, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hv₀_sq, mul_one]
  have hcs_err : |v₀.ofLp ⬝ᵥ (M_err U₁ *ᵥ v₀.ofLp)| ≤ ‖M_err U₁‖ := by
    have hmv : ‖(M_err U₁).toEuclideanLin v₀‖ ≤ ‖M_err U₁‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, frobenius_sq_eq_sum_sq]
      have hrow_cs : ∀ j₁ : Fin 3, ‖((M_err U₁).toEuclideanLin v₀).ofLp j₁‖ ^ 2 ≤
          ∑ j₂ : Fin 3, M_err U₁ j₁ j₂ ^ 2 := fun j₁ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        change (∑ j₂ : Fin 3, M_err U₁ j₁ j₂ * v₀.ofLp j₂) ^ 2 ≤ _
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun j₂ ↦ M_err U₁ j₁ j₂) (fun j₂ ↦ v₀.ofLp j₂)
        have hv₀_sum : ∑ j₂ : Fin 3, v₀.ofLp j₂ ^ 2 = 1 := by
          have hsq := congrArg (· ^ 2) hv₀_norm
          rw [one_pow, EuclideanSpace.norm_sq_eq] at hsq
          simpa only [Real.norm_eq_abs, sq_abs] using hsq
        rw [hv₀_sum, mul_one] at hcs; exact hcs
      exact Finset.sum_le_sum fun j₁ _ ↦ hrow_cs j₁
    have hinner : v₀.ofLp ⬝ᵥ (M_err U₁ *ᵥ v₀.ofLp) =
        inner ℝ v₀ ((M_err U₁).toEuclideanLin v₀) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner]
    exact (abs_real_inner_le_norm v₀ _).trans (by rw [hv₀_norm, one_mul]; exact hmv)
  have hlo : -(α / 2) ≤ v₀.ofLp ⬝ᵥ (M_err U₁ *ᵥ v₀.ofLp) := by
    linarith [(abs_le.mp hcs_err).1, hM_norm]
  linarith

/-! ### 4. Universal-constant counterexample to unrepaired unsaturated LPLR lemma -/

private lemma row0_sketch_prob {d : ℕ} (hd : 4 ≤ d) :
    (scaledSketchMeasure d 3).real
      {S | 10 ≤ ∑ j : Fin 3, (unsatCexMat d * S) ⟨0, by nlinarith⟩ j ^ 2} ≤ 1 / 10 := by
  let A := unsatCexMat d
  let i₀ : Fin (d ^ 2) := ⟨0, by nlinarith⟩
  let A₀ : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ l ↦ A i₀ l
  have hA₀_sq : ‖A₀‖ ^ 2 = 1 := by
    rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_one]
    exact (unsatCexMat_props hd).2.2.2.2.2.2.2.2.2.2.2.1
  have hsum_eq : ∀ S : Matrix (Fin d) (Fin 3) ℝ,
      ∑ j : Fin 3, (A * S) i₀ j ^ 2 = ‖A₀ * S‖ ^ 2 := fun S ↦ by
    rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_one]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [A₀, Matrix.mul_apply]
  have hint : Integrable (fun S ↦ ‖A₀ * S‖ ^ 2) (scaledSketchMeasure d 3) := by
    rw [scaledSketchMeasure_eq_matrixNormalMeasure]
    simp_rw [frobenius_sq_eq_sum_sq, Fin.sum_univ_one, Matrix.mul_apply]
    exact integrable_finsetSum _ fun j _ ↦ (memLp_finsetSum _ fun l _ ↦
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 _ 1 l j 2).const_mul _).integrable_sq
  have hexp : ∫ S, ‖A₀ * S‖ ^ 2 ∂scaledSketchMeasure d 3 = 1 :=
    (integral_frobenius_mul_scaledSketchMeasure (by decide) A₀).trans hA₀_sq
  have hset_eq : {S : Matrix (Fin d) (Fin 3) ℝ |
      10 ≤ ∑ j : Fin 3, (unsatCexMat d * S) ⟨0, by nlinarith⟩ j ^ 2} =
      {S | 10 ≤ ‖A₀ * S‖ ^ 2} := by
    ext S; simp only [Set.mem_ofPred_eq, ← hsum_eq S]; rfl
  rw [hset_eq]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun S ↦ sq_nonneg ‖A₀ * S‖) hint 10
  change 10 * (scaledSketchMeasure d 3).real {S | 10 ≤ ‖A₀ * S‖ ^ 2} ≤ _ at hmarkov
  rw [hexp] at hmarkov; linarith

private lemma unsatCex_good_event_error_ge {d B : ℕ} {R_Q R_Q' : ℝ} (hd : 4 ≤ d)
    (hRQ : 0 < R_Q) (hB : 1 ≤ B) (hΔ : quantStep R_Q B ≤ 1 / 100)
    (hRQ'_ge : 3 / Real.sqrt (d : ℝ) ≤ R_Q')
    {S : Matrix (Fin d) (Fin 3) ℝ} {U₁ : Matrix (Fin (d ^ 2)) (Fin 3) ℝ}
    (hS_max : (unsatCexMat d * S).entryMaxNorm ≤ R_Q)
    (hS_row0 : ∑ j : Fin 3, (unsatCexMat d * S) ⟨0, by nlinarith⟩ j ^ 2 < 10)
    (hL_min : 20 ≤ (ditheredMatrixQuant R_Q B (unsatCexMat d * S) U₁).minSingularValue) :
    let A := unsatCexMat d
    let L := ditheredMatrixQuant R_Q B (A * S) U₁
    (L.pinv * A).entryMaxNorm ≤ R_Q' ∧ 49 / 100 ≤ ‖L * (L.pinv * A) - A‖ ^ 2 := by
  intro A L
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, hfrobA, hcolA, hrow0A, _⟩ := unsatCexMat_props hd
  have hL_pos : 0 < L.minSingularValue := by linarith
  have hpinv_op : ‖L.pinv.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 20 :=
    (opNorm_pinv_eq_inv_minSingularValue hL_pos).le.trans
      (by rw [one_div]; exact inv_anti₀ (by norm_num) hL_min)
  have hmax_W : (L.pinv * A).entryMaxNorm ≤ R_Q' := by
    have h1 : (L.pinv * A).entryMaxNorm ≤ 1 / (10 * Real.sqrt (d : ℝ)) := by
      refine (Matrix.entryMaxNorm_le_iff _).mpr ⟨by positivity, fun j l ↦ ?_⟩
      let c_l : EuclideanSpace ℝ (Fin (d ^ 2)) := WithLp.toLp 2 (fun i ↦ A i l)
      have happ : (L.pinv * A) j l = (L.pinv.toEuclideanLin c_l).ofLp j := by
        simp [c_l, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      calc |(L.pinv * A) j l|
          = ‖(L.pinv.toEuclideanLin c_l).ofLp j‖ := by rw [happ, Real.norm_eq_abs]
        _ ≤ ‖L.pinv.toEuclideanLin c_l‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖L.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖c_l‖ :=
            L.pinv.toEuclideanLin.toContinuousLinearMap.le_opNorm c_l
        _ ≤ (1 / 20) * (2 / Real.sqrt (d : ℝ)) :=
            mul_le_mul hpinv_op (hcolA l) (norm_nonneg _) (by norm_num)
        _ = 1 / (10 * Real.sqrt (d : ℝ)) := by ring
    refine h1.trans (le_trans ?_ hRQ'_ge)
    rw [div_le_div_iff₀ (by positivity) hsqrt_d_pos]; linarith
  refine ⟨hmax_W, ?_⟩
  set W := L.pinv * A
  have hA_norm : ‖A‖ ≤ 6 / 5 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hfrobA.trans (by norm_num))
  have hW_norm : ‖W‖ ≤ 3 / 50 := by
    calc ‖W‖ ≤ ‖L.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A‖ :=
          Matrix.frobenius_norm_mul_le_opNorm_mul L.pinv A
      _ ≤ (1 / 20) * (6 / 5) := mul_le_mul hpinv_op hA_norm (norm_nonneg _) (by norm_num)
      _ = 3 / 50 := by norm_num
  let i₀ : Fin (d ^ 2) := ⟨0, by nlinarith⟩
  have hL_row0 : ∑ j : Fin 3, L i₀ j ^ 2 ≤ 25 := by
    have hE0 : ∀ j : Fin 3, |(L - A * S) i₀ j| ≤ 1 / 100 := fun j ↦
      (abs_ditheredMatrixQuant_sub_apply_le hRQ hB hS_max U₁ i₀ j).trans hΔ
    have hpt : ∀ j : Fin 3, L i₀ j ^ 2 ≤ 2 * (A * S) i₀ j ^ 2 + 2 * (1 / 100 : ℝ) ^ 2 := fun j ↦ by
      have heq : L i₀ j = (A * S) i₀ j + (L - A * S) i₀ j := by simp
      have hsq : ((L - A * S) i₀ j) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE0 j) 2
      rw [heq]; nlinarith [sq_nonneg ((A * S) i₀ j - (L - A * S) i₀ j)]
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  let r_LW : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((L * W).row i₀)
  let r_A : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A.row i₀)
  have hr_A_norm : ‖r_A‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simpa [r_A, Matrix.row_apply, Real.norm_eq_abs, sq_abs] using hrow0A
  have hr_LW_norm : ‖r_LW‖ ≤ 3 / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hcs_l : ∀ l : Fin d, ‖r_LW.ofLp l‖ ^ 2 ≤
        (∑ j : Fin 3, L i₀ j ^ 2) * (∑ j : Fin 3, W j l ^ 2) := fun l ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      simpa [r_LW, Matrix.row_apply, Matrix.mul_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun j ↦ L i₀ j) (fun j ↦ W j l)
    have hsum_W : ∑ l : Fin d, ∑ j : Fin 3, W j l ^ 2 = ‖W‖ ^ 2 := by
      rw [Finset.sum_comm, frobenius_sq_eq_sum_sq]
    calc ∑ l : Fin d, ‖r_LW.ofLp l‖ ^ 2
        ≤ ∑ l : Fin d, (∑ j : Fin 3, L i₀ j ^ 2) * (∑ j : Fin 3, W j l ^ 2) :=
          Finset.sum_le_sum fun l _ ↦ hcs_l l
      _ = (∑ j : Fin 3, L i₀ j ^ 2) * ‖W‖ ^ 2 := by rw [← Finset.mul_sum, hsum_W]
      _ ≤ 25 * (3 / 50 : ℝ) ^ 2 :=
          mul_le_mul hL_row0 (pow_le_pow_left₀ (norm_nonneg _) hW_norm 2) (sq_nonneg _)
            (by norm_num)
      _ = (3 / 10 : ℝ) ^ 2 := by norm_num
  have hdiff_norm : (7 : ℝ) / 10 ≤ ‖r_LW - r_A‖ := by
    have htri := norm_sub_le (r_LW : EuclideanSpace ℝ (Fin d)) (r_LW - r_A)
    rw [sub_sub_cancel, hr_A_norm] at htri; linarith
  have hdiff_sq : (49 : ℝ) / 100 ≤ ∑ l : Fin d, ((L * W - A) i₀ l) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 10) hdiff_norm 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    refine (by norm_num : (49 : ℝ) / 100 = (7 / 10) ^ 2).trans_le (hsq.trans_eq ?_)
    exact Finset.sum_congr rfl fun l _ ↦ by simp [r_LW, r_A, Real.norm_eq_abs, sq_abs]
  rw [frobenius_sq_eq_sum_sq]
  exact hdiff_sq.trans (Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg ((L * W - A) i l)) (Finset.mem_univ i₀))

/-- Universal-constant counterexample to the unrepaired unsaturated-event expected-error bound for
randomized `LPLR` factorization: for every `C > 0`, there exist dimensions `n, d ≥ 1`, bit budgets
`B, B' ≥ 1`, and a full-column-rank matrix `A : Matrix (Fin n) (Fin d) ℝ` (`A.rank = d`) satisfying
all bounded-row-norm, spectral-gap, accuracy, and unrepaired bit-budget hypotheses with `k = 1`,
`m = 3`, `R = 1`, and `ε = 1 / 50`, such that the expected squared Frobenius error restricted to
the joint unsaturation event exceeds `1 / 3`, strictly above
`(1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4`, proved under standard Lean
axioms. -/
theorem counterexample_lplr_unsaturated_unrepaired (C : ℝ) (hC : 0 < C) :
    ∃ (n d B B' : ℕ) (A : Matrix (Fin n) (Fin d) ℝ),
      let R : ℝ := 1
      let ε : ℝ := 1 / 50
      let k : ℕ := 1
      let m : ℕ := 3
      let R_Q : ℝ := lplrFirstDynamicRange R n m ε
      let R_Q' : ℝ := 2 * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)
      let μ := (scaledSketchMeasure d m).prod
        ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
      let Ecal : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
          Matrix (Fin m) (Fin d) ℝ) :=
        {ω | (A * ω.1).entryMaxNorm ≤ R_Q ∧
          ((ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R_Q'}
      let g := fun ω : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
          Matrix (Fin m) (Fin d) ℝ ↦ Ecal.indicator (fun ω ↦
            let L := ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1
            ‖L * ditheredMatrixQuant R_Q' B' (L.pinv * A) ω.2.2 - A‖ ^ 2) ω
      1 ≤ n ∧ 1 ≤ d ∧ 1 ≤ B ∧ 1 ≤ B' ∧
      HasBoundedRowNorms A R ∧ A.rank = d ∧ 1 ≤ k ∧ k + 2 ≤ m ∧ m < A.rank ∧ m + 2 ≤ d ∧
      0 < ε ∧ ε ≤ 4 * (n : ℝ) * R ^ 2 * A.rankCondNumber ^ 2 / sketchAspectRatio d m ∧
      0 < Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε ∧
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio d m) + 1 + lplrTailParam n m R ε) /
          (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)) ∧
      max (Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (n : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio d m - 1 - 1 / (m : ℝ))) *
        Real.sqrt (Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1))
        (lplrPaperBitBudgetB2 C A k m R ε) ≤ (B : ℝ) ∧
      Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) *
        Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) ≤ (B' : ℝ) ∧
      MeasurableSet Ecal ∧ Integrable g μ ∧
      (1 : ℝ) / 3 < ∫ ω, g ω ∂μ ∧
      (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 < 1 / 3 ∧
      ¬(∫ ω, g ω ∂μ ≤ (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4) := by
  obtain ⟨d, hd₀, hdC⟩ : ∃ d : ℕ, 60000000 ≤ d ∧ 2 * C ≤ Real.sqrt (d : ℝ) :=
    ⟨max 60000000 ⌈(2 * C) ^ 2⌉₊, le_max_left _ _,
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))⟩
  have hd4 : 4 ≤ d := by omega
  have hd_mul : d * 60000000 ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left d hd₀
  have hdn_sq : d < d ^ 2 := by omega
  have h0_sq : 0 < d ^ 2 := by omega
  have h1_sq : 1 ≤ d ^ 2 := by omega
  have hN2400 : 2400 ≤ d ^ 2 - d := by omega
  let A := unsatCexMat d
  let ε : ℝ := 1 / 50
  set R_Q := lplrFirstDynamicRange 1 (d ^ 2) 3 ε
  set R_Q' := 2 * lplrPaperKappa A 1 3 1 ε /
    (Real.sqrt (sketchAspectRatio d 3) - 1 - lplrTailParam (d ^ 2) 3 1 ε)
  set b₁ := Real.logb 2 (2 * (1 : ℝ) * truncCondNumber A 1 * Real.sqrt (2 * ((d ^ 2 : ℕ) : ℝ)) /
    Real.sqrt (ε * (sketchAspectRatio d 3 - 1 - 1 / ((3 : ℕ) : ℝ))) *
    Real.sqrt (Real.log (16 * (1 : ℝ) ^ 2 * ((d ^ 2 : ℕ) : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε)) + 1)
  let B : ℕ := ⌈b₁⌉₊
  set b' := Real.logb 2 (4 * (1 : ℝ) * lplrPaperKappa A 1 3 1 ε /
    (Real.sqrt (sketchAspectRatio d 3) - 1 - lplrTailParam (d ^ 2) 3 1 ε) *
    Real.sqrt (((d ^ 2 : ℕ) : ℝ) * (d : ℝ) / ε) + 1)
  let B' : ℕ := max 1 ⌈b'⌉₊
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hb'_le : b' ≤ (B' : ℝ) := (Nat.le_ceil b').trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨hrow, hrank, _, _, _, _, _, hcond, htrunc, _, _, _, hzero_bot⟩ := unsatCexMat_props hd4
  obtain ⟨hRQ_pos, hB1, hb_max, hgap, h1sub, hRQ'_ge, hΔ_le, hα_ge⟩ :=
    unsatCex_param_and_bit_bounds hC hd₀ hdC
  change 800 ≤ ((d ^ 2 - d : ℕ) : ℝ) * (quantStep R_Q B ^ 2 / 4) at hα_ge
  have hd_real : (60000000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₀
  have hd_pos : (0 : ℝ) < d := by linarith
  have hRQ'_pos : 0 < R_Q' := (div_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)).trans_le hRQ'_ge
  obtain ⟨hEcal_meas, hg_int⟩ := integrable_unsat_indicator (m := 3) A hRQ_pos hB1 hRQ'_pos hB'1
  have hε_ub : ε ≤ 4 * ((d ^ 2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 * A.rankCondNumber ^ 2 /
      sketchAspectRatio d 3 := by
    rw [hcond, sketchAspectRatio_def]; push_cast
    dsimp [ε]; rw [le_div_iff₀ (by positivity)]
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ d)
    have hlhs : (d : ℝ) / (50 * 3) ≤ 4000000 * (d : ℝ) ^ 4 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
        calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
          _ ≤ (d : ℝ) * (d : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hd_pos.le
          _ = (d : ℝ) ^ 4 := by ring
      linarith
    linarith
  obtain ⟨G_U, hGU_meas, hGU_compl, hGU_min⟩ :=
    zero_rows_minSingularValue_prob hdn_sq hN2400 hRQ_pos hB1
  set μ_S := scaledSketchMeasure d 3
  set μ_1 := matrixDitherMeasure (d ^ 2) 3
  set μ_2 := matrixDitherMeasure 3 d
  let Bad_S1 : Set (Matrix (Fin d) (Fin 3) ℝ) := {S | R_Q < (A * S).entryMaxNorm}
  let Bad_S2 : Set (Matrix (Fin d) (Fin 3) ℝ) :=
    {S | 10 ≤ ∑ j : Fin 3, (A * S) ⟨0, h0_sq⟩ j ^ 2}
  have hBad_S1_meas : MeasurableSet Bad_S1 :=
    measurableSet_lt measurable_const (Matrix.continuous_entryMaxNorm.measurable.comp
      (by rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]; fun_prop))
  have hBad_S2_meas : MeasurableSet Bad_S2 :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦
      (by simp only [Matrix.mul_apply]; fun_prop :
        Measurable fun S : Matrix (Fin d) (Fin 3) ℝ ↦ (A * S) _ j).pow_const 2)
  have hBad_S1_prob : μ_S.real Bad_S1 ≤ 1 / 100 := by
    refine (measureReal_lplrFirstDynamicRange_lt_maxNorm_le hrow h1_sq
      (by decide) (by dsimp [ε]; norm_num)).trans ?_
    have hn_ge : (1 : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1_sq
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hBad_S2_prob : μ_S.real Bad_S2 ≤ 1 / 10 := row0_sketch_prob hd4
  let G_S : Set (Matrix (Fin d) (Fin 3) ℝ) := (Bad_S1 ∪ Bad_S2)ᶜ
  have hGS_meas : MeasurableSet G_S := (hBad_S1_meas.union hBad_S2_meas).compl
  have hGS_prob : (89 : ℝ) / 100 ≤ μ_S.real G_S := by
    have hsum := probReal_add_probReal_compl (μ := μ_S) (hBad_S1_meas.union hBad_S2_meas)
    have hun := measureReal_union_le (μ := μ_S) Bad_S1 Bad_S2
    dsimp [G_S]; linarith
  have hGU_prob : (49 : ℝ) / 50 ≤ μ_1.real G_U := by
    have hsum := probReal_add_probReal_compl (μ := μ_1) hGU_meas
    linarith
  let G_good : Set (Matrix (Fin d) (Fin 3) ℝ × Matrix (Fin (d ^ 2)) (Fin 3) ℝ) := G_S ×ˢ G_U
  have hG_good_meas : MeasurableSet G_good := hGS_meas.prod hGU_meas
  have hG_good_prob : (4 : ℝ) / 5 ≤ (μ_S.prod μ_1).real G_good := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    calc (4 : ℝ) / 5 ≤ (89 / 100) * (49 / 50) := by norm_num
      _ ≤ μ_S.real G_S * μ_1.real G_U := mul_le_mul hGS_prob hGU_prob (by norm_num)
          measureReal_nonneg
  set Ecal : Set (Matrix (Fin d) (Fin 3) ℝ × Matrix (Fin (d ^ 2)) (Fin 3) ℝ ×
      Matrix (Fin 3) (Fin d) ℝ) :=
    {ω | (A * ω.1).entryMaxNorm ≤ R_Q ∧
      ((ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R_Q'}
  set g : Matrix (Fin d) (Fin 3) ℝ × Matrix (Fin (d ^ 2)) (Fin 3) ℝ ×
      Matrix (Fin 3) (Fin d) ℝ → ℝ :=
    fun ω ↦ Ecal.indicator (fun ω ↦
      let L := ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1
      ‖L * ditheredMatrixQuant R_Q' B' (L.pinv * A) ω.2.2 - A‖ ^ 2) ω
  have hp_ass := MeasureTheory.measurePreserving_prodAssoc μ_S μ_1 μ_2
  have hg_ass_int : Integrable (fun q ↦ g (MeasurableEquiv.prodAssoc q))
      ((μ_S.prod μ_1).prod μ_2) := hp_ass.integrable_comp_of_integrable hg_int
  have hint_eq : ∫ ω, g ω ∂(μ_S.prod (μ_1.prod μ_2)) =
      ∫ z, (∫ U₂, g (z.1, z.2, U₂) ∂μ_2) ∂(μ_S.prod μ_1) := by
    rw [← hp_ass.integral_comp' g, MeasureTheory.integral_prod _ hg_ass_int]
    rfl
  have hslice_ge : ∀ z : Matrix (Fin d) (Fin 3) ℝ × Matrix (Fin (d ^ 2)) (Fin 3) ℝ,
      G_good.indicator (fun _ ↦ (49 : ℝ) / 100) z ≤ ∫ U₂, g (z.1, z.2, U₂) ∂μ_2 := by
    intro z
    by_cases hz : z ∈ G_good
    · rw [indicator_of_mem hz]
      have hzS : z.1 ∉ Bad_S1 ∧ z.1 ∉ Bad_S2 := not_or.mp hz.1
      have hS_max : (A * z.1).entryMaxNorm ≤ R_Q := not_lt.mp hzS.1
      have hS_row0 : ∑ j : Fin 3, (A * z.1) ⟨0, h0_sq⟩ j ^ 2 < 10 := not_le.mp hzS.2
      have hmin_ge : 20 ≤ (ditheredMatrixQuant R_Q B (A * z.1) z.2).minSingularValue := by
        have hsqrt20 :
            (20 : ℝ) ≤ Real.sqrt (((d ^ 2 - d : ℕ) : ℝ) * (quantStep R_Q B ^ 2 / 4) / 2) :=
          Real.le_sqrt_of_sq_le (by linarith only [hα_ge])
        exact hsqrt20.trans (hGU_min hzero_bot z.1 z.2 hz.2)
      obtain ⟨hW_max, herr_ge⟩ := unsatCex_good_event_error_ge hd4 hRQ_pos hB1 hΔ_le hRQ'_ge
        hS_max hS_row0 hmin_ge
      have hmem_Ecal : ∀ U₂ : Matrix (Fin 3) (Fin d) ℝ, (z.1, z.2, U₂) ∈ Ecal :=
        fun _ ↦ ⟨hS_max, hW_max⟩
      set L := ditheredMatrixQuant R_Q B (A * z.1) z.2
      have hfun_eq : (fun U₂ : Matrix (Fin 3) (Fin d) ℝ ↦ g (z.1, z.2, U₂)) =
          fun U₂ ↦ ‖(L * (L.pinv * A) - A) +
            L * (ditheredMatrixQuant R_Q' B' (L.pinv * A) U₂ - L.pinv * A)‖ ^ 2 := by
        ext U₂
        dsimp only [g]
        rw [indicator_of_mem (hmem_Ecal U₂)]
        congr 2; rw [Matrix.mul_sub]; abel
      rw [hfun_eq, integral_frobenius_add_mul_ditheredMatrixQuant_sub_sq hRQ'_pos hB'1 hW_max
        (L * (L.pinv * A) - A) L]
      have hnn : 0 ≤ ∫ U₂,
          ‖L * (ditheredMatrixQuant R_Q' B' (L.pinv * A) U₂ - L.pinv * A)‖ ^ 2 ∂μ_2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    · rw [indicator_of_notMem hz]
      exact integral_nonneg fun U₂ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hint_ind : Integrable (G_good.indicator fun _ ↦ (49 : ℝ) / 100) (μ_S.prod μ_1) :=
    (integrable_const ((49 : ℝ) / 100)).indicator hG_good_meas
  have hlhs_gt : (1 : ℝ) / 3 < ∫ ω, g ω ∂(μ_S.prod (μ_1.prod μ_2)) := by
    rw [hint_eq]
    calc (1 : ℝ) / 3 < (4 / 5) * (49 / 100) := by norm_num
      _ ≤ (μ_S.prod μ_1).real G_good * (49 / 100) :=
          mul_le_mul_of_nonneg_right hG_good_prob (by norm_num)
      _ = ∫ z, G_good.indicator (fun _ ↦ (49 : ℝ) / 100) z ∂(μ_S.prod μ_1) := by
          rw [integral_indicator_const _ hG_good_meas, smul_eq_mul]
      _ ≤ ∫ z, (∫ U₂, g (z.1, z.2, U₂) ∂μ_2) ∂(μ_S.prod μ_1) :=
          integral_mono hint_ind hg_ass_int.integral_prod_left hslice_ge
  have hrhs_lt : (1 + oversamplingRatio 1 3) * ‖A.truncatedSVD 1 - A‖ ^ 2 + 3 * ε / 4 < 1 / 3 := by
    have hov : oversamplingRatio 1 3 = 1 := by rw [oversamplingRatio_def]; norm_num
    have htr_le : ‖A.truncatedSVD 1 - A‖ ^ 2 ≤ 1 / 1000 :=
      htrunc.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    rw [hov]; dsimp [ε]; linarith
  refine ⟨d ^ 2, d, B, B', A, ?_⟩
  exact ⟨h1_sq, by omega, hB1, hB'1, hrow, hrank, le_rfl, le_rfl,
    by rw [hrank]; omega, by omega, by norm_num, hε_ub, hgap, h1sub, hb_max, hb'_le,
    hEcal_meas, hg_int, hlhs_gt, hrhs_lt, not_le_of_gt (hrhs_lt.trans hlhs_gt)⟩

/-- Negation of the universal-constant unrepaired unsaturated-event `LPLR` expected-error claim,
proved under standard Lean axioms. -/
theorem not_exists_const_lplr_unsaturated_unrepaired :
    ¬∃ C : ℝ, 0 < C ∧ ∀ {n d k m B B' : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ},
      HasBoundedRowNorms A R → 1 ≤ n → 1 ≤ k → k + 2 ≤ m → m ≤ A.rank → m + 2 ≤ d →
      0 < ε → ε ≤ 4 * (n : ℝ) * R ^ 2 * A.rankCondNumber ^ 2 / sketchAspectRatio d m →
      0 < Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε →
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio d m) + 1 + lplrTailParam n m R ε) /
          (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)) →
      1 ≤ B → 1 ≤ B' →
      max (Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (n : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio d m - 1 - 1 / (m : ℝ))) *
        Real.sqrt (Real.log (16 * R ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) / ε)) + 1))
        (lplrPaperBitBudgetB2 C A k m R ε) ≤ (B : ℝ) →
      Real.logb 2 (4 * R * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε) *
        Real.sqrt ((n : ℝ) * (d : ℝ) / ε) + 1) ≤ (B' : ℝ) →
      let R_Q := lplrFirstDynamicRange R n m ε
      let R_Q' := 2 * lplrPaperKappa A k m R ε /
        (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)
      let μ := (scaledSketchMeasure d m).prod
        ((matrixDitherMeasure n m).prod (matrixDitherMeasure m d))
      let Ecal : Set (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ ×
          Matrix (Fin m) (Fin d) ℝ) :=
        {ω | (A * ω.1).entryMaxNorm ≤ R_Q ∧
          ((ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1).pinv * A).entryMaxNorm ≤ R_Q'}
      ∫ ω, Ecal.indicator (fun ω ↦
          let L := ditheredMatrixQuant R_Q B (A * ω.1) ω.2.1
          ‖L * ditheredMatrixQuant R_Q' B' (L.pinv * A) ω.2.2 - A‖ ^ 2) ω ∂μ ≤
        (1 + oversamplingRatio k m) * ‖A.truncatedSVD k - A‖ ^ 2 + 3 * ε / 4 := by
  rintro ⟨C, hC, hclaim⟩
  obtain ⟨n, d, B, B', A, hn, _, hB1, hB'1, hrow, _, hk, hkm, hmr, hmd, hε_pos, hε_ub, hgap,
    h1sub, hb, hb', _, _, _, _, hnot⟩ := counterexample_lplr_unsaturated_unrepaired C hC
  exact hnot (hclaim hrow hn hk hkm hmr.le hmd hε_pos hε_ub hgap h1sub hB1 hB'1 hb hb')

end Papers.arxiv_2310_11028
