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

public import Papers.arxiv_2310_11028.DynamicRange

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexample to Unrepaired Second-Quantizer Dynamic Range (`arXiv:2310.11028v1`)

Universal-constant counterexample refuting the unrepaired `κ(A_k)`-branch dynamic-range bound for
`Q(A * S)† * A` across all `C > 0` on genuine full-rank `400 × 400` matrices satisfying every
standing and local assumption of the paper, proved under standard Lean axioms.

## Source correspondence

- `\label{subapp:quantization-second-low-rank-factor}`,
  `\label{eq:lower-bound_bit-budget-Q_1}` (`arXiv:2310.11028v1`):
  `exists_measurableSet_counterexample_second_quantizer_unrepaired`,
  `counterexample_maxNorm_second_quantizer_unrepaired`,
  `not_exists_const_measureReal_maxNorm_second_quantizer_unrepaired`.

## Formalization Notes

- In `\label{lem:max-norm-second-quantizer-input}` (`arXiv:2310.11028v1`, `main.tex` lines
  1624–1815), equation `\label{eq:lower-bound-sigma_min(AS)-step-2}` asserts `σ_min(V_kᵀ S) =
  σ_min(S)` for `V_kᵀ S ∈ ℝ^{k × m}` even when `1 ≤ k < m`, where `rank(V_kᵀ S) ≤ k < m` forces
  `σ_min(V_kᵀ S) = 0`. For `A = diag(1, 10⁻⁴, …, 10⁻⁴) ∈ ℝ^{400 × 400}`, `k = 1`, `m = 3`,
  `R = 1`, `ε = 10⁻³`, and arbitrary `C > 0`, the unrepaired threshold `2 κ / (√γ - 1 - t)` is
  below `29 / 100` while `(Q(A * S)† * A).entryMaxNorm ≥ 3 / 7` with probability at least `1 / 200`.
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private noncomputable abbrev cexMat : Matrix (Fin 400) (Fin 400) ℝ :=
  Matrix.diagonal fun i : Fin 400 ↦ if i = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4

private def cexEye : Matrix (Fin 400) (Fin (min 400 400)) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private noncomputable def cexSVD : Matrix.CompactSVD 400 400 (min 400 400) :=
  ⟨cexEye, fun i ↦ if (i : ℕ) = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4, cexEye⟩

private lemma cexEye_transpose_mul_self :
    cexEyeᵀ * cexEye = (1 : Matrix (Fin (min 400 400)) (Fin (min 400 400)) ℝ) := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j₁.1, by omega⟩]
  · by_cases hj : j₁ = j₂
    · subst hj; simp [cexEye]
    · have hval : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hj (Fin.ext h)
      simp [cexEye, hj, hval]
  · intro i _ hi; have hne : (i : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hi (Fin.ext h)
    simp [cexEye, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isOrderedThinSVD_cexSVD : cexSVD.IsOrderedThinSVD cexMat := by
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨cexEye_transpose_mul_self, cexEye_transpose_mul_self, ?_, ?_⟩, ?_⟩
  · intro i; dsimp [cexSVD]; split_ifs <;> positivity
  · ext i j
    rw [Matrix.CompactSVD.eval_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
    · by_cases hij : i = j
      · subst hij; have hi0 : (i = 0) ↔ ((i : ℕ) = 0) := Fin.ext_iff
        simp only [cexMat, cexSVD, cexEye, Matrix.diagonal_apply_eq, Matrix.of_apply, ↓reduceIte,
          one_mul, mul_one, hi0]
      · have hji : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
        simp [cexMat, cexSVD, cexEye, hij, hji]
    · intro k _ hk; have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      simp [cexSVD, cexEye, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i j hij; dsimp [cexSVD]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
    · have hj : (j : ℕ) ≠ 0 := by omega
      simp [hi, hj]

private lemma cexMat_spectral_props :
    HasBoundedRowNorms cexMat 1 ∧ cexMat.rank = 400 ∧
      cexMat.toEuclideanLin.singularValues 0 = 1 ∧
      cexMat.toEuclideanLin.singularValues 1 = (10 : ℝ)⁻¹ ^ 4 ∧
      ‖cexMat.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      truncCondNumber cexMat 1 = 1 ∧
      ‖cexMat.truncatedSVD 1 - cexMat‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 5 ∧
      1 ≤ ‖cexMat‖ ^ 2 := by
  have hthin := isOrderedThinSVD_cexSVD
  have hrow : HasBoundedRowNorms cexMat 1 := by
    rw [hasBoundedRowNorms_iff]; refine ⟨one_pos, fun i ↦ ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp only [Matrix.row_apply, cexMat, Matrix.diagonal_apply_eq, Real.norm_eq_abs, sq_abs]
      split_ifs <;> norm_num
    · intro j _ hji; simp [cexMat, Matrix.diagonal_apply_ne' _ hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrank : cexMat.rank = 400 := by
    have hfilt : (Finset.univ.filter fun i : Fin (min 400 400) ↦ 0 < cexSVD.s i) = Finset.univ := by
      rw [Finset.filter_eq_self]; intro i _; dsimp [cexSVD]; split_ifs <;> positivity
    rw [← hthin.card_pos_eq_rank, hfilt]; simp
  have hs0 : cexMat.toEuclideanLin.singularValues 0 = 1 := by
    simpa [cexSVD] using (hthin.singularValues_eq ⟨0, by decide⟩).symm
  have hs1 : cexMat.toEuclideanLin.singularValues 1 = (10 : ℝ)⁻¹ ^ 4 := by
    simpa [cexSVD] using (hthin.singularValues_eq ⟨1, by decide⟩).symm
  have hop : ‖cexMat.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    simpa [cexSVD] using (hthin.singularValues_zero_eq_l2_opNorm (by decide)).symm
  have hcond : truncCondNumber cexMat 1 = 1 := by rw [truncCondNumber_def, hop, hs0, div_one]
  have htrunc : ‖cexMat.truncatedSVD 1 - cexMat‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 5 := by
    rw [norm_sub_rev, Matrix.frobenius_norm_sub_truncatedSVD_sq]
    have hle : ∀ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin 400)) (Fintype.card (Fin 400))) ↦ 1 ≤ (j : ℕ)),
        (cexMat.toEuclideanLin.singularValues j) ^ 2 ≤ ((10 : ℝ)⁻¹ ^ 4) ^ 2 := by
      intro j hj
      have hj1 : (j : ℕ) ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
      have hj_lt : (j : ℕ) < min 400 400 := by
        have h2 := j.2; simp only [Fintype.card_fin] at h2; exact h2
      have hval : cexMat.toEuclideanLin.singularValues j = (10 : ℝ)⁻¹ ^ 4 := by
        simpa [cexSVD, hj1] using (hthin.singularValues_eq ⟨j.1, hj_lt⟩).symm
      rw [hval]
    refine (Finset.sum_le_card_nsmul _ _ (((10 : ℝ)⁻¹ ^ 4) ^ 2) hle).trans ?_
    have hcard : (Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin 400)) (Fintype.card (Fin 400))) ↦ 1 ≤ (j : ℕ))).card ≤
        400 := (Finset.card_le_univ _).trans_eq (by simp)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans (by norm_num)
  have hF1 : 1 ≤ ‖cexMat‖ ^ 2 := by
    rw [frobenius_sq_eq_sum_sq]
    have h00 : (1 : ℝ) ≤ cexMat 0 0 ^ 2 := by simp [cexMat]
    exact h00.trans ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (cexMat 0 j))
      (Finset.mem_univ 0)).trans (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (cexMat i j)) (Finset.mem_univ 0)))
  exact ⟨hrow, hrank, hs0, hs1, hop, hcond, htrunc, hF1⟩

private lemma cex_param_bounds :
    1 < lplrFirstDynamicRange 1 400 3 ((10 : ℝ)⁻¹ ^ 3) ∧
      0 < Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ((10 : ℝ)⁻¹ ^ 3) ∧
      0 < 1 - (cexMat.toEuclideanLin.singularValues 1 / cexMat.toEuclideanLin.singularValues 0) *
        ((Real.sqrt (sketchAspectRatio 400 3) + 1 + lplrTailParam 400 3 1 ((10 : ℝ)⁻¹ ^ 3)) /
          (Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ((10 : ℝ)⁻¹ ^ 3))) ∧
      2 * lplrPaperKappa cexMat 1 3 1 ((10 : ℝ)⁻¹ ^ 3) /
        (Real.sqrt (sketchAspectRatio 400 3) - 1 - lplrTailParam 400 3 1 ((10 : ℝ)⁻¹ ^ 3)) <
        29 / 100 := by
  obtain ⟨_, _, hs0, hs1, _, hcond, _, _⟩ := cexMat_spectral_props
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 3
  let γ := sketchAspectRatio 400 3
  let t := lplrTailParam 400 3 1 ε
  have hγ_eq : γ = 400 / 3 := by dsimp [γ]; rw [sketchAspectRatio_def]; norm_num
  have hsqrtγ_lo : (23 : ℝ) / 2 < Real.sqrt γ := by
    rw [hγ_eq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrtγ_hi : Real.sqrt γ < 12 := by
    rw [hγ_eq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp1_lo : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp18 : (12800000 : ℝ) < Real.exp 18 := by
    have hpow : (5 / 2 : ℝ) ^ 18 < Real.exp 1 ^ 18 :=
      pow_lt_pow_left₀ hexp1_lo (by norm_num) (by decide)
    rw [Real.exp_one_pow] at hpow; norm_num at hpow ⊢; linarith
  have ht_hi : t < 7 / 2 := by
    dsimp [t]; rw [lplrTailParam_def,
      show 32 * ((400 : ℕ) : ℝ) * (1 : ℝ) ^ 2 / ε = 12800000 by dsimp [ε]; norm_num]
    have hlog : Real.log 12800000 < 18 := by simpa using Real.log_lt_log (by norm_num) hexp18
    rw [Real.sqrt_lt' (by norm_num)]; norm_num at hlog ⊢; linarith
  have hRQ_gt1 : 1 < lplrFirstDynamicRange 1 400 3 ε := by
    rw [lplrFirstDynamicRange_def, one_mul,
      show 16 * (1 : ℝ) ^ 2 * ((400 : ℕ) : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε = 7680000000 by
        dsimp [ε]; norm_num]
    have hexp2 : Real.exp 2 < 7680000000 := by
      have h3 : Real.exp 1 ^ 2 < (3 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      rw [Real.exp_one_pow] at h3; norm_num at h3 ⊢; linarith
    have hlog2 : 2 < Real.log 7680000000 := by simpa using Real.log_lt_log (Real.exp_pos 2) hexp2
    exact Real.lt_sqrt_of_sq_lt (by norm_num at hlog2 ⊢; linarith)
  have hden_lo : 7 < Real.sqrt γ - 1 - t := by linarith
  have hden_pos : 0 < Real.sqrt γ - 1 - t := by linarith
  have hnum_hi : Real.sqrt γ + 1 + t < 33 / 2 := by linarith [lplrTailParam_nonneg 400 3 1 ε]
  have hrat_hi : (Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t) < 3 := by
    rw [div_lt_iff₀ hden_pos]; linarith
  have h1_sub_lo : (9997 : ℝ) / 10000 < 1 -
      (cexMat.toEuclideanLin.singularValues 1 / cexMat.toEuclideanLin.singularValues 0) *
        ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t)) := by
    rw [hs1, hs0, div_one]; nlinarith
  have hκ_hi : lplrPaperKappa cexMat 1 3 1 ε < 10000 / 9997 := by
    rw [lplrPaperKappa_def]
    refine (min_le_right _ _).trans_lt ?_
    rw [hcond, show (1 - 1 : ℕ) = 0 from rfl]
    change 1 / (1 - (cexMat.toEuclideanLin.singularValues 1 /
      cexMat.toEuclideanLin.singularValues 0) *
      ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t))) < 10000 / 9997
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hκ_nn : 0 ≤ lplrPaperKappa cexMat 1 3 1 ε := by
    rw [lplrPaperKappa_def, le_min_iff, hcond, show (1 - 1 : ℕ) = 0 from rfl]
    refine ⟨Matrix.rankCondNumber_nonneg cexMat, div_nonneg zero_le_one ?_⟩
    change 0 ≤ 1 - (cexMat.toEuclideanLin.singularValues 1 /
      cexMat.toEuclideanLin.singularValues 0) * ((Real.sqrt γ + 1 + t) / (Real.sqrt γ - 1 - t))
    linarith
  have hrhs : 2 * lplrPaperKappa cexMat 1 3 1 ε / (Real.sqrt γ - 1 - t) < 29 / 100 := by
    rw [div_lt_iff₀ hden_pos]; nlinarith
  dsimp only [γ, t, ε] at h1_sub_lo
  exact ⟨hRQ_gt1, hden_pos, by linarith, hrhs⟩

private def cexGoodSketchSet : Set (Matrix (Fin 400) (Fin 3) ℝ) :=
  {S | S 0 0 ∈ Set.Ioc (1 / 2) 1 ∧ S 0 1 ∈ Set.Ioc (-(1 / 2)) (1 / 2) ∧
    S 0 2 ∈ Set.Ioc (-(1 / 2)) (1 / 2)} ∩ {S | S.entryMaxNorm ≤ 4}

private lemma measurableSet_cexGoodSketchSet : MeasurableSet cexGoodSketchSet := by
  have hm00 : MeasurableSet {S : Matrix (Fin 400) (Fin 3) ℝ | S 0 0 ∈ Set.Ioc (1 / 2) 1} :=
    measurableSet_Ioc.preimage Matrix.measurable_apply
  have hm01 : MeasurableSet {S : Matrix (Fin 400) (Fin 3) ℝ | S 0 1 ∈ Set.Ioc (-(1 / 2)) (1 / 2)} :=
    measurableSet_Ioc.preimage Matrix.measurable_apply
  have hm02 : MeasurableSet {S : Matrix (Fin 400) (Fin 3) ℝ | S 0 2 ∈ Set.Ioc (-(1 / 2)) (1 / 2)} :=
    measurableSet_Ioc.preimage Matrix.measurable_apply
  have hm_max : MeasurableSet {S : Matrix (Fin 400) (Fin 3) ℝ | S.entryMaxNorm ≤ 4} :=
    measurableSet_le Matrix.continuous_entryMaxNorm.measurable measurable_const
  exact (hm00.inter (hm01.inter hm02)).inter hm_max

private lemma gaussianQ_sqrt3_bounds :
    (1 : ℝ) / 20 < gaussianQ (Real.sqrt 3 / 2) - gaussianQ (Real.sqrt 3) ∧
      1 / 2 < 1 - 2 * gaussianQ (Real.sqrt 3 / 2) := by
  set x₁ := Real.sqrt 3 / 2; set x₂ := Real.sqrt 3
  have hs3_lo : (173 : ℝ) / 100 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < 174 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2pi_lo : (12 : ℝ) / 5 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have h2pi_hi : Real.sqrt (2 * Real.pi) < 13 / 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hexp3_lo : (271 / 100 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
  have hexp3_hi : Real.exp 3 < (11 / 4 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
  have hexp_38_pow : Real.exp (3 / 8) ^ 8 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_38_hi : Real.exp (3 / 8) < 3 / 2 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 8
    rw [hexp_38_pow] at hpow; norm_num at hpow hexp3_hi; linarith
  have hexp_38_lo : (7 : ℝ) / 5 < Real.exp (3 / 8) := by
    by_contra! hle
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle 8
    rw [hexp_38_pow] at hpow; norm_num at hpow hexp3_lo; linarith
  have hexp_neg38_lo : (2 : ℝ) / 3 < Real.exp (-(3 / 8)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact hexp_38_hi.trans_eq (by norm_num)
  have hexp_neg38_hi : Real.exp (-(3 / 8)) < 5 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact (by norm_num : (5 / 7 : ℝ)⁻¹ = 7 / 5).trans_lt hexp_38_lo
  have hpdf1_eq : gaussianPDFReal 0 1 x₁ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 8)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hx₁_sq : x₁ ^ 2 / 2 = 3 / 8 := by
      dsimp [x₁]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hx₁_sq]
  have hpdf1_lo : (10 : ℝ) / 39 < gaussianPDFReal 0 1 x₁ := by
    rw [hpdf1_eq]
    have hinv : (5 : ℝ) / 13 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      exact h2pi_hi.trans_eq (by norm_num)
    nlinarith
  have hpdf1_hi : gaussianPDFReal 0 1 x₁ < 25 / 84 := by
    rw [hpdf1_eq]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < 5 / 12 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      exact (by norm_num : (5 / 12 : ℝ)⁻¹ = 12 / 5).trans_lt h2pi_lo
    nlinarith [Real.exp_pos (-(3 / 8))]
  have hQ1_lo : (200 : ℝ) / 1209 < gaussianQ x₁ := by
    have hb := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x₁
    have hx₁_sq : x₁ ^ 2 + 4 = 19 / 4 := by
      dsimp [x₁]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hs19 : Real.sqrt (x₁ ^ 2 + 4) < 11 / 5 := by
      rw [hx₁_sq, Real.sqrt_lt' (by norm_num)]; norm_num
    have hden_hi : Real.sqrt (x₁ ^ 2 + 4) + x₁ < 31 / 10 := by dsimp [x₁] at *; linarith
    have hden_pos : 0 < Real.sqrt (x₁ ^ 2 + 4) + x₁ := by dsimp [x₁]; positivity
    refine lt_trans ?_ hb
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hQ2_hi : gaussianQ x₂ < 5 / 44 := by
    have hc := ProbabilityTheory.gaussianQ_lt_half_mul_exp_neg_sq_div_two
      (show 0 < x₂ by dsimp [x₂]; positivity)
    have hx₂_sq : -x₂ ^ 2 / 2 = -(3 / 2 : ℝ) := by
      dsimp [x₂]; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hx₂_sq] at hc
    have hexp_32_lo : (22 : ℝ) / 5 < Real.exp (3 / 2) := by
      by_contra! hle
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow hexp3_lo; linarith
    have hexp_neg32 : Real.exp (-(3 / 2)) < 5 / 22 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      exact (by norm_num : (5 / 22 : ℝ)⁻¹ = 22 / 5).trans_lt hexp_32_lo
    linarith
  have hQ1_hi : gaussianQ x₁ < 1 / 4 := by
    have hm := ProbabilityTheory.gaussianQ_le_mitrinovic (show 0 ≤ x₁ by dsimp [x₁]; positivity)
    have hx₁_pi : (9 : ℝ) / 5 < Real.sqrt (x₁ ^ 2 + 8 / Real.pi) := by
      have h8pi : (160 : ℝ) / 63 < 8 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_d2]
      have hx₁_sq : x₁ ^ 2 = 3 / 4 := by dsimp [x₁]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    have hden_lo : (13 : ℝ) / 5 < x₁ + Real.sqrt (x₁ ^ 2 + 8 / Real.pi) := by
      dsimp [x₁] at *; linarith
    refine hm.trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma measureReal_cexGoodSketchSet_ge :
    (1 : ℝ) / 200 ≤ (scaledSketchMeasure 400 3).real cexGoodSketchSet := by
  let μ_pi := Measure.pi fun _ : Fin 400 × Fin 3 ↦ gaussianReal 0 1
  let Φ : (Fin 400 × Fin 3 → ℝ) → Matrix (Fin 400) (Fin 3) ℝ :=
    fun x ↦ (Real.sqrt (3 : ℝ))⁻¹ • Matrix.of fun i j ↦ x (i, j)
  have hp_smul : MeasurePreserving (fun G : Matrix (Fin 400) (Fin 3) ℝ ↦ (Real.sqrt (3 : ℝ))⁻¹ • G)
      (TauCeti.Probability.stdGaussianMatrix 400 3) (scaledSketchMeasure 400 3) :=
    ⟨(continuous_const_smul _).measurable, (scaledSketchMeasure_def 400 3).symm⟩
  have hp : MeasurePreserving Φ μ_pi (scaledSketchMeasure 400 3) :=
    hp_smul.comp (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix 400 3)
  let Row0Box : Set (Matrix (Fin 400) (Fin 3) ℝ) :=
    {S | S 0 0 ∈ Set.Ioc (1 / 2) 1 ∧ S 0 1 ∈ Set.Ioc (-(1 / 2)) (1 / 2) ∧
      S 0 2 ∈ Set.Ioc (-(1 / 2)) (1 / 2)}
  have hRow0_meas : MeasurableSet Row0Box :=
    (measurableSet_Ioc.preimage Matrix.measurable_apply).inter
      ((measurableSet_Ioc.preimage Matrix.measurable_apply).inter
        (measurableSet_Ioc.preimage Matrix.measurable_apply))
  let boxSets : Fin 400 × Fin 3 → Set ℝ := fun p ↦
    if p = (0, 0) then Set.Ioc (Real.sqrt 3 / 2) (Real.sqrt 3)
    else if p = (0, 1) ∨ p = (0, 2) then Set.Ioc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2)
    else Set.univ
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hscale : ∀ y a b : ℝ, (Real.sqrt 3)⁻¹ * y ∈ Set.Ioc a b ↔
      y ∈ Set.Ioc (Real.sqrt 3 * a) (Real.sqrt 3 * b) := fun y a b ↦ by
    simp only [mem_Ioc, inv_mul_eq_div, lt_div_iff₀' hs3_pos, div_le_iff₀' hs3_pos]
  have hpre : Φ ⁻¹' Row0Box = Set.univ.pi boxSets := by
    ext x; simp only [mem_preimage, Row0Box, mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun ⟨h0, h1, h2⟩ ⟨i, j⟩ ↦ ?_, fun hx ↦ ?_⟩
    · dsimp [boxSets]
      split_ifs with hp0 hp12
      · cases hp0
        have h0' := (hscale (x (0, 0)) (1 / 2) 1).mp h0
        exact ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
      · rcases hp12 with h1' | h2'
        · cases h1'
          have h1'' := (hscale (x (0, 1)) (-(1 / 2)) (1 / 2)).mp h1
          exact ⟨by linarith [h1''.1], by linarith [h1''.2]⟩
        · cases h2'
          have h2'' := (hscale (x (0, 2)) (-(1 / 2)) (1 / 2)).mp h2
          exact ⟨by linarith [h2''.1], by linarith [h2''.2]⟩
      · exact trivial
    · have hx0 : x (0, 0) ∈ Set.Ioc (Real.sqrt 3 / 2) (Real.sqrt 3) := hx (0, 0)
      have hx1 : x (0, 1) ∈ Set.Ioc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) := hx (0, 1)
      have hx2 : x (0, 2) ∈ Set.Ioc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) := hx (0, 2)
      exact ⟨(hscale (x (0, 0)) (1 / 2) 1).mpr ⟨by linarith [hx0.1], by linarith [hx0.2]⟩,
        (hscale (x (0, 1)) (-(1 / 2)) (1 / 2)).mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩,
        (hscale (x (0, 2)) (-(1 / 2)) (1 / 2)).mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩
  have hIoc_Q : ∀ {a b : ℝ}, a ≤ b →
      (gaussianReal 0 1).real (Set.Ioc a b) = gaussianQ a - gaussianQ b := fun {a b} hab ↦ by
    have hun : (gaussianReal 0 1).real (Set.Ioc a b ∪ Set.Ioi b) =
        (gaussianReal 0 1).real (Set.Ioc a b) + (gaussianReal 0 1).real (Set.Ioi b) :=
      measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    rw [Set.Ioc_union_Ioi_eq_Ioi hab, ← gaussianQ_eq_measureReal_Ioi,
      ← gaussianQ_eq_measureReal_Ioi] at hun
    linarith
  have hRow0_prob : (1 : ℝ) / 80 < (scaledSketchMeasure 400 3).real Row0Box := by
    rw [← hp.measureReal_preimage hRow0_meas.nullMeasurableSet, hpre, Measure.real, Measure.pi_pi,
      ENNReal.toReal_prod, Fintype.prod_prod_type, Finset.prod_eq_single (0 : Fin 400)]
    · rw [Fin.prod_univ_three]
      have hb0 : boxSets (0, 0) = Set.Ioc (Real.sqrt 3 / 2) (Real.sqrt 3) := rfl
      have hb1 : boxSets (0, 1) = Set.Ioc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) := rfl
      have hb2 : boxSets (0, 2) = Set.Ioc (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) := rfl
      change _ < (gaussianReal 0 1).real (boxSets (0, 0)) *
        (gaussianReal 0 1).real (boxSets (0, 1)) * (gaussianReal 0 1).real (boxSets (0, 2))
      rw [hb0, hb1, hb2, hIoc_Q (by linarith : Real.sqrt 3 / 2 ≤ Real.sqrt 3),
        hIoc_Q (by linarith : -(Real.sqrt 3 / 2) ≤ Real.sqrt 3 / 2), gaussianQ_neg]
      obtain ⟨hd1, hd2⟩ := gaussianQ_sqrt3_bounds
      have hm1 : (1 / 20 : ℝ) * (1 / 2) <
          (gaussianQ (Real.sqrt 3 / 2) - gaussianQ (Real.sqrt 3)) *
            (1 - gaussianQ (Real.sqrt 3 / 2) - gaussianQ (Real.sqrt 3 / 2)) := by nlinarith
      nlinarith
    · intro i _ hi0; refine Finset.prod_eq_one fun j _ ↦ ?_
      have hb : boxSets (i, j) = Set.univ := by simp [boxSets, hi0]
      rw [hb]; exact probReal_univ
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hId_rows : HasBoundedRowNorms (1 : Matrix (Fin 400) (Fin 400) ℝ) 1 := by
    rw [hasBoundedRowNorms_iff]; refine ⟨one_pos, fun i ↦ ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne' hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htail : (scaledSketchMeasure 400 3).real {S | 4 < S.entryMaxNorm} < 1 / 1000 := by
    have hm := measureReal_maxNorm_mul_scaledSketch_gt_lt hId_rows (by decide) (m := 3) (by decide)
      (by norm_num : (0 : ℝ) < 4)
    simp only [Matrix.one_mul] at hm
    refine hm.trans ?_
    rw [show -((3 : ℕ) : ℝ) * (4 : ℝ) ^ 2 / (2 * 1 ^ 2) = -(24 : ℝ) by norm_num, Real.exp_neg]
    have hexp24 : (2 : ℝ) ^ 24 < Real.exp 24 := by
      rw [show (24 : ℝ) = (24 : ℕ) by norm_num, ← Real.exp_one_pow]
      exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
    have hinv : (Real.exp 24)⁻¹ < ((2 : ℝ) ^ 24)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 24) (by positivity)).mpr hexp24
    norm_num at hinv ⊢; linarith
  have hunion : Row0Box ⊆ cexGoodSketchSet ∪ {S | 4 < S.entryMaxNorm} := fun S hS ↦ by
    by_cases h4 : S.entryMaxNorm ≤ 4
    · exact Or.inl ⟨hS, h4⟩
    · exact Or.inr (lt_of_not_ge h4)
  have hle := (measureReal_mono hunion).trans
    (measureReal_union_le (μ := scaledSketchMeasure 400 3) _ _)
  linarith

private lemma cexGoodSketchSet_pinv_lower {R_Q : ℝ} {B : ℕ} (hRQ : 1 < R_Q) (hB1 : 1 ≤ B)
    (hΔ : quantStep R_Q B ≤ (10 : ℝ)⁻¹ ^ 4) {S : Matrix (Fin 400) (Fin 3) ℝ}
    (hS : S ∈ cexGoodSketchSet) (U₁ : Matrix (Fin 400) (Fin 3) ℝ) :
    (cexMat * S).entryMaxNorm ≤ R_Q ∧
      (3 : ℝ) / 7 ≤ ((ditheredMatrixQuant R_Q B (cexMat * S) U₁).pinv * cexMat).entryMaxNorm := by
  obtain ⟨⟨h00, h01, h02⟩, hSmax⟩ := hS
  have habs01 : |S 0 1| ≤ 1 / 2 := abs_le.mpr ⟨h01.1.le, h01.2⟩
  have habs02 : |S 0 2| ≤ 1 / 2 := abs_le.mpr ⟨h02.1.le, h02.2⟩
  have habs00 : |S 0 0| ≤ 1 := abs_le.mpr ⟨by linarith [h00.1], h00.2⟩
  have hAS1 : (cexMat * S).entryMaxNorm ≤ 1 := by
    refine (Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun i j ↦ ?_⟩
    rw [cexMat, Matrix.diagonal_mul]
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, one_mul]
      fin_cases j
      · exact habs00
      · exact habs01.trans (by norm_num)
      · exact habs02.trans (by norm_num)
    · simp only [hi, ↓reduceIte, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 4)]
      have hij : |S i j| ≤ 4 := (Matrix.abs_entry_le_entryMaxNorm S i j).trans hSmax
      linarith
  have hAS_RQ : (cexMat * S).entryMaxNorm ≤ R_Q := hAS1.trans hRQ.le
  refine ⟨hAS_RQ, ?_⟩
  set L := ditheredMatrixQuant R_Q B (cexMat * S) U₁
  set E := L - cexMat * S
  have hE : ∀ i j, |E i j| ≤ (10 : ℝ)⁻¹ ^ 4 := fun i j ↦
    (abs_ditheredMatrixQuant_sub_apply_le (zero_lt_one.trans hRQ) hB1 hAS_RQ U₁ i j).trans hΔ
  let e₀ : EuclideanSpace ℝ (Fin 400) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin 3) := L.pinv.toEuclideanLin e₀
  have hw_col : ∀ j : Fin 3, |w.ofLp j| ≤ (L.pinv * cexMat).entryMaxNorm := fun j ↦ by
    have heq : (L.pinv * cexMat) j 0 = w.ofLp j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [w, e₀, cexMat, Matrix.toLpLin_apply, Matrix.mulVec_single]
      · intro l _ hl0; simp [cexMat, Matrix.diagonal_apply_ne _ hl0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rw [← heq]; exact Matrix.abs_entry_le_entryMaxNorm (L.pinv * cexMat) j 0
  set q : ℝ := ∑ j : Fin 3, S 0 j ^ 2
  have hq_lo : (1 : ℝ) / 4 < q := by
    dsimp [q]; rw [Fin.sum_univ_three]
    nlinarith [h00.1, sq_nonneg (S 0 1), sq_nonneg (S 0 2)]
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j : Fin 3 ↦ q⁻¹ * S 0 j
  have hu₀_l1 : ∑ j : Fin 3, |u₀.ofLp j| ≤ 8 := by
    have hq_inv : q⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact (by norm_num : (4 : ℝ)⁻¹ = 1 / 4).trans_le hq_lo.le
    simp only [u₀, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < q)),
      ← Finset.mul_sum, Fin.sum_univ_three]
    have hsum2 : |S 0 0| + |S 0 1| + |S 0 2| ≤ 2 := by linarith
    have hsum_nn : 0 ≤ |S 0 0| + |S 0 1| + |S 0 2| := by positivity
    nlinarith
  have hres_coord : ∀ i : Fin 400, |(L.toEuclideanLin u₀ - e₀).ofLp i| ≤ 4 * (10 : ℝ)⁻¹ ^ 3 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hAS0 : ((cexMat * S) *ᵥ u₀.ofLp) 0 = 1 := by
        simp only [cexMat, Matrix.diagonal_mul, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, u₀]
        have hsum : (∑ j : Fin 3, S 0 j * (q⁻¹ * S 0 j)) = q⁻¹ * q := by
          dsimp [q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum, inv_mul_cancel₀ (by linarith)]
      have hdiff : (L.toEuclideanLin u₀ - e₀).ofLp 0 = ∑ j : Fin 3, E 0 j * u₀.ofLp j := by
        have hL : L = cexMat * S + E := by simp [E]
        have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
        change (L *ᵥ u₀.ofLp) 0 - e₀.ofLp 0 = _
        rw [hL, Matrix.add_mulVec, Pi.add_apply, hAS0, he0, add_sub_cancel_left]
        rfl
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ j : Fin 3, |E 0 j * u₀.ofLp j| ≤ ∑ j : Fin 3, (10 : ℝ)⁻¹ ^ 4 * |u₀.ofLp j| :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hE 0 j) (abs_nonneg _)
      rw [← Finset.mul_sum] at hle; linarith
    · have hLi : ∀ j : Fin 3, |L i j| ≤ 5 * (10 : ℝ)⁻¹ ^ 4 := fun j ↦ by
        have h1 : L i j = (cexMat * S) i j + E i j := by simp [E]
        have h2 : |(cexMat * S) i j| ≤ 4 * (10 : ℝ)⁻¹ ^ 4 := by
          rw [cexMat, Matrix.diagonal_mul]; simp only [hi, ↓reduceIte, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 4)]
          have hij : |S i j| ≤ 4 := (Matrix.abs_entry_le_entryMaxNorm S i j).trans hSmax
          linarith
        rw [h1]; exact (abs_add_le _ _).trans (by linarith [hE i j])
      have hdiff : (L.toEuclideanLin u₀ - e₀).ofLp i = ∑ j : Fin 3, L i j * u₀.ofLp j := by
        have he0 : e₀.ofLp i = 0 := by simp [e₀, hi]
        change (L *ᵥ u₀.ofLp) i - e₀.ofLp i = _
        rw [he0, sub_zero]; rfl
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ j : Fin 3, |L i j * u₀.ofLp j| ≤ ∑ j : Fin 3, 5 * (10 : ℝ)⁻¹ ^ 4 * |u₀.ofLp j| :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hLi j) (abs_nonneg _)
      rw [← Finset.mul_sum] at hle; linarith
  have hres_u₀ : ‖L.toEuclideanLin u₀ - e₀‖ ≤ 1 / 10 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 400)),
        ‖(L.toEuclideanLin u₀ - e₀).ofLp i‖ ^ 2 ≤ (4 * (10 : ℝ)⁻¹ ^ 3) ^ 2 := fun i _ ↦ by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hres_coord i) 2
    exact (Finset.sum_le_card_nsmul _ _ _ hle).trans (by simp; norm_num)
  have hres_w : ‖L.toEuclideanLin w - e₀‖ ≤ 1 / 10 :=
    (L.isLeastSquaresSol_pinv e₀ u₀).trans hres_u₀
  have hw0_abs : |(L.toEuclideanLin w).ofLp 0 - 1| ≤ 1 / 10 := by
    have hp := (PiLp.norm_apply_le (L.toEuclideanLin w - e₀) 0).trans hres_w
    have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
    simpa [he0, Real.norm_eq_abs] using hp
  have hw0_ge : (9 : ℝ) / 10 ≤ ∑ j : Fin 3, L 0 j * w.ofLp j := by
    have h1 := (abs_le.mp hw0_abs).1
    change -(1 / 10) ≤ (L *ᵥ w.ofLp) 0 - 1 at h1
    simp only [Matrix.mulVec, dotProduct] at h1
    linarith
  have hL0_sum : ∑ j : Fin 3, |L 0 j| ≤ 21 / 10 := by
    have hL0 : ∀ j : Fin 3, |L 0 j| ≤ |S 0 j| + (10 : ℝ)⁻¹ ^ 4 := fun j ↦ by
      have h1 : L 0 j = S 0 j + E 0 j := by
        have : (cexMat * S) 0 j = S 0 j := by simp [cexMat, Matrix.diagonal_mul]
        linarith [show E 0 j = L 0 j - (cexMat * S) 0 j from rfl]
      rw [h1]; exact (abs_add_le _ _).trans (by linarith [hE 0 j])
    rw [Fin.sum_univ_three]
    linarith [hL0 0, hL0 1, hL0 2, habs00, habs01, habs02]
  have hsum_le : ∑ j : Fin 3, L 0 j * w.ofLp j ≤ (21 / 10) * (L.pinv * cexMat).entryMaxNorm := by
    calc ∑ j : Fin 3, L 0 j * w.ofLp j
        ≤ ∑ j : Fin 3, |L 0 j| * |w.ofLp j| :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ j : Fin 3, |L 0 j| * (L.pinv * cexMat).entryMaxNorm :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_col j) (abs_nonneg _)
      _ = (∑ j : Fin 3, |L 0 j|) * (L.pinv * cexMat).entryMaxNorm := (Finset.sum_mul _ _ _).symm
      _ ≤ (21 / 10) * (L.pinv * cexMat).entryMaxNorm :=
          mul_le_mul_of_nonneg_right hL0_sum (Matrix.entryMaxNorm_nonneg _)
  linarith

/-- Measurable saturation witness for the unrepaired second-quantizer dynamic-range formula: for
every real `C`, on `A = diag(1, 10⁻⁴, …, 10⁻⁴) ∈ ℝ^{400 × 400}` with `k = 1`, `m = 3`, `R = 1`,
and `ε = 10⁻³`, there exist `B ≥ 1` above both unrepaired bit-budget thresholds and a measurable
event `E` of probability at least `1 / 200` on which the first quantizer is unsaturated while
`(Q(A * S)† * A).entryMaxNorm` strictly exceeds `2 κ / (√γ - 1 - t)`. -/
theorem exists_measurableSet_counterexample_second_quantizer_unrepaired (C : ℝ) :
    let A : Matrix (Fin 400) (Fin 400) ℝ :=
      Matrix.diagonal fun i : Fin 400 ↦ if i = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4
    let R : ℝ := 1
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 3
    let k : ℕ := 1
    let m : ℕ := 3
    ∃ B : ℕ, 1 ≤ B ∧
      HasBoundedRowNorms A R ∧ A.rank = 400 ∧ 1 ≤ k ∧ k + 2 ≤ m ∧ m < A.rank ∧
      0 < Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε ∧
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio 400 m) + 1 + lplrTailParam 400 m R ε) /
          (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε)) ∧
      lplrPaperBitBudgetB2 C A k m R ε ≤ (B : ℝ) ∧
      Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (400 : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio 400 m - 1 - 1 / 3)) *
        Real.sqrt (Real.log (16 * R ^ 2 * (400 : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) ≤ (B : ℝ) ∧
      ‖A.truncatedSVD k - A‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 5 ∧ 1 ≤ ‖A‖ ^ 2 ∧
      ∃ E : Set (Matrix (Fin 400) (Fin m) ℝ × Matrix (Fin 400) (Fin m) ℝ), MeasurableSet E ∧
        (1 : ℝ) / 200 ≤ ((scaledSketchMeasure 400 m).prod (matrixDitherMeasure 400 m)).real E ∧
        ∀ z ∈ E, (A * z.1).entryMaxNorm ≤ lplrFirstDynamicRange R 400 m ε ∧
          2 * lplrPaperKappa A k m R ε /
            (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε) <
            ((ditheredMatrixQuant (lplrFirstDynamicRange R 400 m ε) B (A * z.1) z.2).pinv *
              A).entryMaxNorm := by
  dsimp only
  obtain ⟨hrow, hrank, _, _, _, _, htrunc, hF1⟩ := cexMat_spectral_props
  obtain ⟨hRQ_gt1, hden_pos, h1_sub_pos, hrhs_lt⟩ := cex_param_bounds
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 3
  set R_Q := lplrFirstDynamicRange 1 400 3 ε
  set b₂ := lplrPaperBitBudgetB2 C cexMat 1 3 1 ε
  set b₁ := Real.logb 2 (2 * 1 * truncCondNumber cexMat 1 * Real.sqrt (2 * (400 : ℝ)) /
    Real.sqrt (ε * (sketchAspectRatio 400 3 - 1 - 1 / 3)) *
    Real.sqrt (Real.log (16 * (1 : ℝ) ^ 2 * (400 : ℝ) ^ 2 * ((3 : ℕ) : ℝ) / ε)) + 1)
  set b_step := Real.logb 2 (2 * R_Q * 10 ^ 4 + 1)
  let B : ℕ := max 1 ⌈max b₂ (max b₁ b_step)⌉₊
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_ge : max b₂ (max b₁ b_step) ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hb₂_le : b₂ ≤ (B : ℝ) := (le_max_left _ _).trans hB_ge
  have hb₁_le : b₁ ≤ (B : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_ge
  have hb_step_le : b_step ≤ (B : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hB_ge
  have hΔ : quantStep R_Q B ≤ (10 : ℝ)⁻¹ ^ 4 := by
    have hRQ_pos : 0 < R_Q := zero_lt_one.trans hRQ_gt1
    have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < 2 * R_Q * 10 ^ 4 + 1)).mp hb_step_le
    rw [Real.rpow_natCast] at hpow
    rw [quantStep_def, div_le_iff₀ (two_pow_sub_one_pos hB1)]
    linarith
  refine ⟨B, hB1, hrow, hrank, le_rfl, le_rfl, by rw [hrank]; decide, hden_pos, h1_sub_pos, hb₂_le,
    hb₁_le, htrunc, hF1, cexGoodSketchSet ×ˢ Set.univ,
    measurableSet_cexGoodSketchSet.prod MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
    exact measureReal_cexGoodSketchSet_ge
  · intro z hz
    obtain ⟨h1, h2⟩ := cexGoodSketchSet_pinv_lower hRQ_gt1 hB1 hΔ hz.1 z.2
    refine ⟨h1, hrhs_lt.trans_le ((by norm_num : (29 : ℝ) / 100 ≤ 3 / 7).trans h2)⟩

/-- Universal-constant counterexample to the unrepaired second-quantizer dynamic-range bound: for
every real `C`, on `A = diag(1, 10⁻⁴, …, 10⁻⁴) ∈ ℝ^{400 × 400}` with `k = 1`, `m = 3`, `R = 1`, and
`ε = 10⁻³`, there exists `B ≥ 1` above both unrepaired bit-budget thresholds such that
`(Q(A * S)† * A).entryMaxNorm` exceeds `2 κ / (√γ - 1 - t)` with probability at least `1 / 200`,
refuting the claimed `1 - ε / (4 n R²)` lower bound. -/
theorem counterexample_maxNorm_second_quantizer_unrepaired (C : ℝ) :
    let A : Matrix (Fin 400) (Fin 400) ℝ :=
      Matrix.diagonal fun i : Fin 400 ↦ if i = 0 then (1 : ℝ) else (10 : ℝ)⁻¹ ^ 4
    let R : ℝ := 1
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 3
    let k : ℕ := 1
    let m : ℕ := 3
    ∃ B : ℕ, 1 ≤ B ∧
      HasBoundedRowNorms A R ∧ A.rank = 400 ∧ 1 ≤ k ∧ k + 2 ≤ m ∧ m < A.rank ∧
      0 < Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε ∧
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio 400 m) + 1 + lplrTailParam 400 m R ε) /
          (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε)) ∧
      lplrPaperBitBudgetB2 C A k m R ε ≤ (B : ℝ) ∧
      Real.logb 2 (2 * R * truncCondNumber A k * Real.sqrt (2 * (400 : ℝ)) /
        Real.sqrt (ε * (sketchAspectRatio 400 m - 1 - 1 / 3)) *
        Real.sqrt (Real.log (16 * R ^ 2 * (400 : ℝ) ^ 2 * (m : ℝ) / ε)) + 1) ≤ (B : ℝ) ∧
      ‖A.truncatedSVD k - A‖ ^ 2 ≤ (10 : ℝ)⁻¹ ^ 5 ∧ 1 ≤ ‖A‖ ^ 2 ∧
      (1 : ℝ) / 200 ≤ ((scaledSketchMeasure 400 m).prod (matrixDitherMeasure 400 m)).real
        {z | 2 * lplrPaperKappa A k m R ε /
          (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε) <
          ((ditheredMatrixQuant (lplrFirstDynamicRange R 400 m ε) B (A * z.1) z.2).pinv *
            A).entryMaxNorm} ∧
      ¬(1 - ε / (4 * (400 : ℝ) * R ^ 2) ≤
        ((scaledSketchMeasure 400 m).prod (matrixDitherMeasure 400 m)).real
          {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R 400 m ε) B
            (A * z.1) z.2).pinv * A).entryMaxNorm ≤ 2 * lplrPaperKappa A k m R ε /
              (Real.sqrt (sketchAspectRatio 400 m) - 1 - lplrTailParam 400 m R ε)}) := by
  obtain ⟨B, hB1, hrow, hrank, hk, hkm, hmr, hgap, h1sub, hb₂, hb₁, htrunc, hF1, E, hE_meas,
    hE_prob, hE_gt⟩ := exists_measurableSet_counterexample_second_quantizer_unrepaired C
  refine ⟨B, hB1, hrow, hrank, hk, hkm, hmr, hgap, h1sub, hb₂, hb₁, htrunc, hF1, ?_, ?_⟩
  · exact hE_prob.trans (measureReal_mono fun z hz ↦ (hE_gt z hz).2)
  · intro hle
    have hcompl := probReal_add_probReal_compl
      (μ := (scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3)) hE_meas
    have hsub : ((scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3)).real
        {z | ((ditheredMatrixQuant (lplrFirstDynamicRange 1 400 3 ((10 : ℝ)⁻¹ ^ 3)) B
          (cexMat * z.1) z.2).pinv * cexMat).entryMaxNorm ≤
          2 * lplrPaperKappa cexMat 1 3 1 ((10 : ℝ)⁻¹ ^ 3) /
            (Real.sqrt (sketchAspectRatio 400 3) - 1 -
              lplrTailParam 400 3 1 ((10 : ℝ)⁻¹ ^ 3))} ≤
        ((scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3)).real Eᶜ :=
      measureReal_mono fun z hz hzE ↦ (not_lt_of_ge hz) (hE_gt z hzE).2
    have hle' : 1 - ((10 : ℝ)⁻¹ ^ 3) / (4 * (400 : ℝ) * (1 : ℝ) ^ 2) ≤
        ((scaledSketchMeasure 400 3).prod (matrixDitherMeasure 400 3)).real Eᶜ := hle.trans hsub
    have hnum : (199 : ℝ) / 200 < 1 - ((10 : ℝ)⁻¹ ^ 3) / (4 * (400 : ℝ) * (1 : ℝ) ^ 2) := by
      norm_num
    linarith

/-- Negation of the universal-constant unrepaired second-quantizer dynamic-range claim. -/
theorem not_exists_const_measureReal_maxNorm_second_quantizer_unrepaired :
    ¬∃ C : ℝ, 0 < C ∧ ∀ {n d k m B : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {R ε : ℝ},
      HasBoundedRowNorms A R → 1 ≤ n → 1 ≤ k → k + 2 ≤ m → m ≤ A.rank → 0 < ε →
      0 < Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε →
      0 < 1 - (A.toEuclideanLin.singularValues k / A.toEuclideanLin.singularValues (k - 1)) *
        ((Real.sqrt (sketchAspectRatio d m) + 1 + lplrTailParam n m R ε) /
          (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)) →
      lplrPaperBitBudgetB2 C A k m R ε ≤ (B : ℝ) →
      1 - ε / (4 * (n : ℝ) * R ^ 2) ≤
        ((scaledSketchMeasure d m).prod (matrixDitherMeasure n m)).real
          {z | ((ditheredMatrixQuant (lplrFirstDynamicRange R n m ε) B (A * z.1) z.2).pinv *
            A).entryMaxNorm ≤ 2 * lplrPaperKappa A k m R ε /
              (Real.sqrt (sketchAspectRatio d m) - 1 - lplrTailParam n m R ε)} := by
  rintro ⟨C, _, hclaim⟩
  obtain ⟨B, _, hrow, _, hk, hkm, hmr, hgap, h1sub, hb₂, _, _, _, _, hnot⟩ :=
    counterexample_maxNorm_second_quantizer_unrepaired C
  exact hnot (hclaim hrow (by decide) hk hkm hmr.le (by positivity) hgap h1sub hb₂)

end Papers.arxiv_2310_11028
