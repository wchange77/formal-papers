module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16078.Stage2ZeroSafeInversion
public import Papers.arxiv_2106_16078.FiniteSampleNominal

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Sample Concentration of Multiplicative-Noise Covariances (`thm:hatSigmaAB_bounded`)

This module completes the finite-sample Stage-2 covariance concentration analysis in Section 3.3
and Appendix G of Yu Xing, Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers,
*Identification of Linear Systems with Multiplicative Noise from Multiple Trajectory Data*
(`arXiv:2106.16078v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Linear rate upper bounds at `εmax = 1`**: `epsC_le_of_upper`, `epsCD_le_of_upper`,
   `epsDD_le_of_upper`, and `epsSigma_le_of_upper`.
2. **Theorem 3 (`\label{thm:hatSigmaAB_bounded}`, `arxiv.tex`, lines 837–844)**:
   `thm3_hatSigmaAB_bounded_explicit` and `thm3_hatSigmaAB_bounded`, proving that with probability
   at least `1 - δ`, the Stage-2 MALS covariance estimator `[Σ̃̂'_A  Σ̃̂'_B]` satisfies
   `‖[Σ̃̂'_A  Σ̃̂'_B] - [Σ̃'_A  Σ̃'_B]‖₂ ≤ C √(ℓ log(ℓ / δ) / nr)`.
3. **Algebraic counterexample witnesses (`erratum4_sqrt_norm_counterexample`,
   `erratum5_lambdaMin_C_zero_counterexample`)**: concrete counterexamples for the Appendix G
   algebraic/domain discrepancies documented in `Papers/arxiv_2106_16078/README.md`.

## Source correspondence

* Section 3.3 (`arxiv.tex`, lines 837–844): Theorem 3.
* Appendix G (`arxiv.tex`, lines 3538–3675): inversion of Stage-2
  tail probabilities and proof of Theorem 3.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Linear Rate Upper Bounds at `εmax = 1` -/

/-- Linear upper bound on `epsC` when `epsD`, `epsL`, and `epsAB` scale with `u ≤ 1`. -/
theorem epsC_le_of_upper {n m ℓ nr : ℕ} {cN cF cW δ u : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (_hD_nn : 0 ≤ epsD n ℓ nr cF (δ / 17)) (hD_le : epsD n ℓ nr cF (δ / 17) ≤ u)
    (_hL_nn : 0 ≤ epsL n m ℓ nr cW (δ / 34)) (hL_le : epsL n m ℓ nr cW (δ / 34) ≤ u)
    (hAB17_nn : 0 ≤ epsAB nr cN Y Z 1 (δ / 17)) (hAB17_le : epsAB nr cN Y Z 1 (δ / 17) ≤ u)
    (hAB34_nn : 0 ≤ epsAB nr cN Y Z 1 (δ / 34)) (hAB34_le : epsAB nr cN Y Z 1 (δ / 34) ≤ u)
    (hAB68_nn : 0 ≤ epsAB nr cN Y Z 1 (δ / 68)) (hAB68_le : epsAB nr cN Y Z 1 (δ / 68) ≤ u) :
    let kC : ℝ := 5 + 60 * ‖M1‖ + 120 * ‖M1‖ * ‖A‖ + 30 * ‖A‖ ^ 2 + 240 +
      960 * ‖A‖ ^ 2 + 15 + 45 * ‖L1‖ + 45 * ‖L1‖ * ‖B‖ + 45 * ‖L1‖ * ‖A‖ +
      15 * ‖A‖ * ‖B‖ + 135 + 135 * ‖B‖ ^ 2 + 135 * ‖A‖ ^ 2 + 15 + 20 * ‖U‖ + 40 * ‖U‖ * ‖B‖
    0 ≤ epsC nr cN cF cW A B M1 L1 U Y Z 1 δ ∧
      epsC nr cN cF cW A B M1 L1 U Y Z 1 δ ≤ kC * u := by
  refine ⟨epsC_nonneg nr cN cF cW A B M1 L1 U Y Z 1 δ, ?_⟩
  set eD := epsD n ℓ nr cF (δ / 17)
  set eL := epsL n m ℓ nr cW (δ / 34)
  set e17 := epsAB nr cN Y Z 1 (δ / 17)
  set e34 := epsAB nr cN Y Z 1 (δ / 34)
  set e68 := epsAB nr cN Y Z 1 (δ / 68)
  have heD1 : eD ≤ 1 := hD_le.trans hu1
  have heL1 : eL ≤ 1 := hL_le.trans hu1
  have he17_1 : e17 ≤ 1 := hAB17_le.trans hu1
  have he34_1 : e34 ≤ 1 := hAB34_le.trans hu1
  have he68_1 : e68 ≤ 1 := hAB68_le.trans hu1
  have heD_sq : eD ^ 2 ≤ u := (by nlinarith : eD ^ 2 ≤ eD).trans hD_le
  have heL_sq : eL ^ 2 ≤ u := (by nlinarith : eL ^ 2 ≤ eL).trans hL_le
  have he17_sq : e17 ^ 2 ≤ u := (by nlinarith : e17 ^ 2 ≤ e17).trans hAB17_le
  have he34_sq : e34 ^ 2 ≤ u := (by nlinarith : e34 ^ 2 ≤ e34).trans hAB34_le
  have he68_sq : e68 ^ 2 ≤ u := (by nlinarith : e68 ^ 2 ≤ e68).trans hAB68_le
  have he17_4 : e17 ^ 4 ≤ u := by
    have : e17 ^ 4 ≤ e17 ^ 2 := by nlinarith [sq_nonneg e17]
    exact this.trans he17_sq
  have he68_4 : e68 ^ 4 ≤ u := by
    have : e68 ^ 4 ≤ e68 ^ 2 := by nlinarith [sq_nonneg e68]
    exact this.trans he68_sq
  set kC : ℝ := 5 + 60 * ‖M1‖ + 120 * ‖M1‖ * ‖A‖ + 30 * ‖A‖ ^ 2 + 240 +
    960 * ‖A‖ ^ 2 + 15 + 45 * ‖L1‖ + 45 * ‖L1‖ * ‖B‖ + 45 * ‖L1‖ * ‖A‖ +
    15 * ‖A‖ * ‖B‖ + 135 + 135 * ‖B‖ ^ 2 + 135 * ‖A‖ ^ 2 + 15 + 20 * ‖U‖ + 40 * ‖U‖ * ‖B‖
  have hkC_nn : 0 ≤ kC := by positivity
  have hM1_nn : 0 ≤ ‖M1‖ := norm_nonneg M1
  have hA_nn : 0 ≤ ‖A‖ := norm_nonneg A
  have hB_nn : 0 ≤ ‖B‖ := norm_nonneg B
  have hL1_nn : 0 ≤ ‖L1‖ := norm_nonneg L1
  have hU_nn : 0 ≤ ‖U‖ := norm_nonneg U
  have _hA2_nn : 0 ≤ ‖A‖ ^ 2 := sq_nonneg ‖A‖
  have _hB2_nn : 0 ≤ ‖B‖ ^ 2 := sq_nonneg ‖B‖
  have _hMA_nn : 0 ≤ ‖M1‖ * ‖A‖ := mul_nonneg hM1_nn hA_nn
  have _hLB_nn : 0 ≤ ‖L1‖ * ‖B‖ := mul_nonneg hL1_nn hB_nn
  have _hLA_nn : 0 ≤ ‖L1‖ * ‖A‖ := mul_nonneg hL1_nn hA_nn
  have _hAB_nn : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg hA_nn hB_nn
  have _hUB_nn : 0 ≤ ‖U‖ * ‖B‖ := mul_nonneg hU_nn hB_nn
  have hKu : ∀ c : ℝ, 0 ≤ c → c ≤ kC → ∀ v : ℝ, v ≤ u → c * v ≤ kC * u := fun c hc0 hck v hvu ↦
    (mul_le_mul_of_nonneg_left hvu hc0).trans (mul_le_mul_of_nonneg_right hck hu0)
  have hIte : ∀ P : Prop, ∀ [Decidable P], ∀ a : ℝ, a ≤ kC * u →
      (if P then (0 : ℝ) else a) ≤ kC * u := by
    intro P _ a ha; split_ifs
    · exact mul_nonneg hkC_nn hu0
    · exact ha
  have hk_base : (0 : ℝ) ≤ 60 * ‖M1‖ + 120 * ‖M1‖ * ‖A‖ + 30 * ‖A‖ ^ 2 +
      960 * ‖A‖ ^ 2 + 45 * ‖L1‖ + 45 * ‖L1‖ * ‖B‖ + 45 * ‖L1‖ * ‖A‖ +
      15 * ‖A‖ * ‖B‖ + 135 * ‖B‖ ^ 2 + 135 * ‖A‖ ^ 2 + 20 * ‖U‖ + 40 * ‖U‖ * ‖B‖ := by
    positivity
  rw [epsC_def]; dsimp only
  refine max_le (max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_))
    (max_le (max_le ?_ ?_) (max_le ?_ ?_)))
    (max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_))
      (max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_))))
  · exact hKu 5 (by norm_num) (by linarith) eD hD_le
  · exact hIte _ _ (hKu (60 * ‖M1‖) (by positivity) (by linarith) _ he17_sq)
  · exact hIte _ _ (hKu (120 * ‖M1‖ * ‖A‖) (by positivity) (by linarith) _ hAB17_le)
  · exact hIte _ _ (hKu (30 * ‖A‖ ^ 2) (by positivity) (by linarith) _ hD_le)
  · exact hKu 240 (by norm_num) (by linarith) _ he17_4
  · exact hIte _ _ (hKu (960 * ‖A‖ ^ 2) (by positivity) (by linarith) _ he17_sq)
  · exact hKu 15 (by norm_num) (by linarith) _ heD_sq
  · exact hIte _ _ (hKu (45 * ‖L1‖) (by positivity) (by linarith) _ he68_sq)
  · exact hIte _ _ (hKu (45 * ‖L1‖ * ‖B‖) (by positivity) (by linarith) _ hAB34_le)
  · exact hIte _ _ (hKu (45 * ‖L1‖ * ‖A‖) (by positivity) (by linarith) _ hAB34_le)
  · exact hIte _ _ (hKu (15 * ‖A‖ * ‖B‖) (by positivity) (by linarith) _ hL_le)
  · exact hKu 135 (by norm_num) (by linarith) _ he68_4
  · exact hIte _ _ (hKu (135 * ‖B‖ ^ 2) (by positivity) (by linarith) _ he34_sq)
  · exact hIte _ _ (hKu (135 * ‖A‖ ^ 2) (by positivity) (by linarith) _ he34_sq)
  · exact hKu 15 (by norm_num) (by linarith) _ heL_sq
  · exact hIte _ _ (hKu (20 * ‖U‖) (by positivity) (by linarith) _ he17_sq)
  · exact hIte _ _ (hKu (40 * ‖U‖ * ‖B‖) (by positivity) (by linarith) _ hAB17_le)

/-- Linear upper bound on `epsCD` when `epsC` and `epsD` scale with `u`. -/
theorem epsCD_le_of_upper {n m ℓ nr : ℕ} {cN cF cW δ u kC : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hu0 : 0 ≤ u) (_hkC : 0 ≤ kC)
    (_heC_nn : 0 ≤ epsC nr cN cF cW A B M1 L1 U Y Z 1 (δ / 4))
    (heC_le : epsC nr cN cF cW A B M1 L1 U Y Z 1 (δ / 4) ≤ kC * u)
    (heC_1 : kC * u ≤ 1)
    (heD_nn : 0 ≤ epsD n ℓ nr cF (δ / 4))
    (heD_le : epsD n ℓ nr cF (δ / 4) ≤ u) (heD_1 : u ≤ 1) :
    let kCD : ℝ := max (3 * max kC 1) (max (3 * ‖D‖ * kC) (3 * ‖C‖))
    0 ≤ epsCD nr cN cF cW A B M1 L1 U Y Z C D 1 δ ∧
      epsCD nr cN cF cW A B M1 L1 U Y Z C D 1 δ ≤ kCD * u := by
  refine ⟨epsCD_nonneg nr cN cF cW A B M1 L1 U Y Z C D 1 δ, ?_⟩
  set eC := epsC nr cN cF cW A B M1 L1 U Y Z 1 (δ / 4)
  set eD := epsD n ℓ nr cF (δ / 4)
  set kCD : ℝ := max (3 * max kC 1) (max (3 * ‖D‖ * kC) (3 * ‖C‖))
  have hkCD_nn : 0 ≤ kCD := le_trans (by positivity) (le_max_left _ _)
  have heC1 : eC ≤ 1 := heC_le.trans heC_1
  have heD1 : eD ≤ 1 := heD_le.trans heD_1
  have hb1 : 3 * eC ^ 2 ≤ kCD * u := by
    have : eC ^ 2 ≤ eC := by nlinarith
    calc 3 * eC ^ 2 ≤ 3 * (kC * u) := mul_le_mul_of_nonneg_left (this.trans heC_le) (by norm_num)
      _ = (3 * kC) * u := by ring
      _ ≤ (3 * max kC 1) * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hu0
      _ ≤ kCD * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
  have hb2 : 3 * eD ^ 2 ≤ kCD * u := by
    have : eD ^ 2 ≤ eD := by nlinarith
    calc 3 * eD ^ 2 ≤ 3 * u := mul_le_mul_of_nonneg_left (this.trans heD_le) (by norm_num)
      _ = (3 * 1) * u := by ring
      _ ≤ (3 * max kC 1) * u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hu0
      _ ≤ kCD * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
  have hb3 : (if D = 0 then 0 else 3 * ‖D‖ * eC) ≤ kCD * u := by
    split_ifs
    · exact mul_nonneg hkCD_nn hu0
    · calc 3 * ‖D‖ * eC ≤ 3 * ‖D‖ * (kC * u) := mul_le_mul_of_nonneg_left heC_le (by positivity)
        _ = (3 * ‖D‖ * kC) * u := by ring
        _ ≤ kCD * u :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hu0
  have hb4 : (if C = 0 then 0 else 3 * ‖C‖ * eD) ≤ kCD * u := by
    split_ifs
    · exact mul_nonneg hkCD_nn hu0
    · calc 3 * ‖C‖ * eD ≤ 3 * ‖C‖ * u := mul_le_mul_of_nonneg_left heD_le (by positivity)
        _ ≤ kCD * u :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hu0
  rw [epsCD_def]; exact max_le (max_le hb1 hb2) (max_le hb3 hb4)

/-- Linear upper bound on `epsDD` when `epsD` scales with `u`. -/
theorem epsDD_le_of_upper {n m ℓ nr : ℕ} [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
    {cF δ u : ℝ} (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (hUnit : IsUnit (D * Dᵀ)) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (he1_nn : 0 ≤ epsD n ℓ nr cF (δ / 2)) (he1_le : epsD n ℓ nr cF (δ / 2) ≤ u)
    (he2_nn : 0 ≤ epsD n ℓ nr cF ((δ / 2) / gramCovFactor D))
    (he2_le : epsD n ℓ nr cF ((δ / 2) / gramCovFactor D) ≤ u)
    (hu_e0 : 8 * (1 + 2 * Real.sqrt (D * Dᵀ).lambdaMax) * u ≤ (D * Dᵀ).lambdaMin ^ 2) :
    let lamMin := (D * Dᵀ).lambdaMin
    let lamMax := (D * Dᵀ).lambdaMax
    let k0 := 1 + 2 * Real.sqrt lamMax
    let kDD := max (4 * k0 / lamMin ^ 2) ((2 + lamMin / lamMax) / lamMin * k0)
    8 * epsEta0 nr cF D (δ / 2) ≤ 1 * lamMin ^ 2 ∧
      0 ≤ epsDD nr cF D 1 δ ∧ epsDD nr cF D 1 δ ≤ kDD * u := by
  set lamMin := (D * Dᵀ).lambdaMin
  set lamMax := (D * Dᵀ).lambdaMax
  set k0 : ℝ := 1 + 2 * Real.sqrt lamMax
  generalize he1_v : epsD n ℓ nr cF (δ / 2) = e1 at he1_nn he1_le
  generalize he2_v : epsD n ℓ nr cF ((δ / 2) / gramCovFactor D) = e2 at he2_nn he2_le
  have he1_le1 : e1 ≤ 1 := he1_le.trans hu1
  have he2_le1 : e2 ≤ 1 := he2_le.trans hu1
  have he0_nn : 0 ≤ epsEta0 nr cF D (δ / 2) := by rw [epsEta0_def, gramEps0_def, he1_v]; positivity
  have he0_le : epsEta0 nr cF D (δ / 2) ≤ k0 * u := by
    rw [epsEta0_def, gramEps0_def, he1_v]
    have : e1 ^ 2 ≤ e1 := by nlinarith
    calc e1 ^ 2 + 2 * Real.sqrt lamMax * e1 ≤ k0 * e1 := by simp only [k0]; linarith
      _ ≤ k0 * u := mul_le_mul_of_nonneg_left he1_le (by positivity)
  have heM_nn : 0 ≤ epsEtaM nr cF D (δ / 2) := by rw [epsEtaM_def, gramEps0_def, he2_v]; positivity
  have heM_le : epsEtaM nr cF D (δ / 2) ≤ k0 * u := by
    rw [epsEtaM_def, gramEps0_def, he2_v]
    have : e2 ^ 2 ≤ e2 := by nlinarith
    calc e2 ^ 2 + 2 * Real.sqrt lamMax * e2 ≤ k0 * e2 := by simp only [k0]; linarith
      _ ≤ k0 * u := mul_le_mul_of_nonneg_left he2_le (by positivity)
  obtain ⟨hcond, hnn, hle⟩ := gramEpsInv_le_of_upper hUnit hu0 he0_nn he0_le heM_nn heM_le hu_e0
  have heDD_eq : epsDD nr cF D 1 δ =
      gramEpsInv D 1 (epsEta0 nr cF D (δ / 2)) (epsEtaM nr cF D (δ / 2)) := by
    simp only [epsDD_def, epsD1_def, epsD2_def, gramEpsInv_def]
  rw [← heDD_eq] at hnn hle
  exact ⟨hcond, hnn, hle⟩

/-- Linear upper bound on `epsSigma` when `epsCD` and `epsDD` scale with `u`. -/
theorem epsSigma_le_of_upper {n m ℓ nr : ℕ}
    {cN cF cW δ u kCD kDD : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (C : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (_hUnitD : IsUnit (D * Dᵀ)) (hu0 : 0 ≤ u) (_hkCD : 0 ≤ kCD) (_hkDD : 0 ≤ kDD)
    (heCD_nn : 0 ≤ epsCD nr cN cF cW A B M1 L1 U Y Z C D 1 (δ / 4))
    (heCD_le : epsCD nr cN cF cW A B M1 L1 U Y Z C D 1 (δ / 4) ≤ kCD * u)
    (heCD_1 : kCD * u ≤ 1)
    (heDD_nn : 0 ≤ epsDD nr cF D 1 (δ / 4))
    (heDD_le : epsDD nr cF D 1 (δ / 4) ≤ kDD * u)
    (heDD_1 : kDD * u ≤ 1) :
    let lamMin := (D * Dᵀ).lambdaMin
    let Lprod := Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax)
    let kSig : ℝ := max (max (3 * kCD / lamMin) (3 * kCD)) (max (3 * Lprod * kDD) (3 * kDD))
    0 ≤ epsSigma nr cN cF cW A B M1 L1 U Y Z C D 1 δ ∧
      epsSigma nr cN cF cW A B M1 L1 U Y Z C D 1 δ ≤ kSig * u := by
  refine ⟨epsSigma_nonneg nr cN cF cW A B M1 L1 U Y Z C D 1 δ, ?_⟩
  set lamMin := (D * Dᵀ).lambdaMin
  set Lprod := Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax)
  set kSig : ℝ := max (max (3 * kCD / lamMin) (3 * kCD)) (max (3 * Lprod * kDD) (3 * kDD))
  have hkSig_nn : 0 ≤ kSig := le_trans (by positivity) (le_max_right _ _)
  set eCD := epsCD nr cN cF cW A B M1 L1 U Y Z C D 1 (δ / 4)
  set eDD := epsDD nr cF D 1 (δ / 4)
  have heCD1 : eCD ≤ 1 := heCD_le.trans heCD_1
  have heDD1 : eDD ≤ 1 := heDD_le.trans heDD_1
  have hb1 : 3 * eCD / lamMin ≤ kSig * u := by
    by_cases hmin : lamMin = 0
    · simp only [hmin, div_zero]
      exact mul_nonneg hkSig_nn hu0
    · have hmin_pos : 0 < lamMin :=
        lt_of_le_of_ne (posSemidef_mul_transpose_self D).lambdaMin_nonneg (Ne.symm hmin)
      calc 3 * eCD / lamMin ≤ 3 * (kCD * u) / lamMin :=
            div_le_div_of_nonneg_right (by linarith) hmin_pos.le
        _ = (3 * kCD / lamMin) * u := by ring
        _ ≤ kSig * u :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hu0
  have hb2 : 3 * eCD ^ 2 ≤ kSig * u := by
    have : eCD ^ 2 ≤ eCD := by nlinarith
    calc 3 * eCD ^ 2 ≤ 3 * (kCD * u) := mul_le_mul_of_nonneg_left (this.trans heCD_le) (by norm_num)
      _ = (3 * kCD) * u := by ring
      _ ≤ kSig * u :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hu0
  have hb3 : (if C = 0 then 0 else 3 * Lprod * eDD) ≤ kSig * u := by
    split_ifs
    · exact mul_nonneg hkSig_nn hu0
    · calc 3 * Lprod * eDD ≤ 3 * Lprod * (kDD * u) :=
            mul_le_mul_of_nonneg_left heDD_le (by positivity)
        _ = (3 * Lprod * kDD) * u := by ring
        _ ≤ kSig * u :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hu0
  have hb4 : 3 * eDD ^ 2 ≤ kSig * u := by
    have : eDD ^ 2 ≤ eDD := by nlinarith
    calc 3 * eDD ^ 2 ≤ 3 * (kDD * u) := mul_le_mul_of_nonneg_left (this.trans heDD_le) (by norm_num)
      _ = (3 * kDD) * u := by ring
      _ ≤ kSig * u :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hu0
  rw [epsSigma_def]; exact max_le (max_le hb1 hb2) (max_le hb3 hb4)

/-! ### 2. Theorem 3 — Explicit and Asymptotic Forms -/

/-- **Theorem 3 (`\label{thm:hatSigmaAB_bounded}`, explicit non-asymptotic form)**: when `nr ≥ 1`
lies in the Stage-2 validity region for `εmax > 0`, with probability at least `1 - δ` the Stage-2
MALS covariance estimator satisfies `‖[Σ̃̂'_A  Σ̃̂'_B] - [Σ̃'_A  Σ̃'_B]‖₂ ≤ epsSigma ... δ`. -/
theorem thm3_hatSigmaAB_bounded_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ nr : ℕ} [NeZero n] [NeZero m] (hnr : 1 ≤ nr)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : Fin nr → Ω → Fin n → ℝ}
    {u : Fin nr → ℕ → Ω → Fin m → ℝ} {Abar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Fin nr → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ}
    {cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB' εmax δ : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar)
    (hdev : DeviationBounds μ ℓ SigmaA' SigmaB' x₀ u Abar Bbar cμ cDeltaX cν cSigmaA' cSigmaB')
    (hεmax : 0 < εmax) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (he0_1088 : 8 * eps0 nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
      (nominalDesignZ A B μ₀ ν ℓ) ((δ / 1088) / 8) ≤
      εmax * ((nominalDesignZ A B μ₀ ν ℓ) * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).lambdaMin ^ 2)
    (heAB_sq1088 : epsAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax (δ / 1088) ≤
      (3 / 4 : ℝ) * εmax ^ 2)
    (heAB_lin1088 : nominalDesignY A B μ₀ ν ℓ ≠ 0 →
      epsAB nr (constCN A B ℓ cX cU cAbar cBbar cμ cν)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ) εmax (δ / 1088) ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt
        (((nominalDesignY A B μ₀ ν ℓ) * (nominalDesignY A B μ₀ ν ℓ)ᵀ).lambdaMax *
          ((nominalDesignZ A B μ₀ ν ℓ) * (nominalDesignZ A B μ₀ ν ℓ)ᵀ).lambdaMax))
    (heEta0_8 : 8 * epsEta0 nr
      (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) ((δ / 4) / 2) ≤
      εmax * ((nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) *
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)ᵀ).lambdaMin ^ 2)
    (heDD_half : epsDD nr
      (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax (δ / 4) ≤ εmax / 2)
    (heSigma_lt : epsSigma nr
      (constCN A B ℓ cX cU cAbar cBbar cμ cν)
      (constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB')
      (constCW A B ℓ cX cU cAbar cBbar cμ cν) A B
      (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
      (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
      (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) εmax δ <
      etaMax A B
        (nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalBlockL1 A B μ₀ ν ℓ) (nominalBlockU ν Ubar ℓ)
        (nominalDesignY A B μ₀ ν ℓ) (nominalDesignZ A B μ₀ ν ℓ)
        (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ)
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ) (εmax / 2)) :
    let x_emp := fun ω (k : Fin nr) t ↦ multiRolloutState A B Abar Bbar x₀ u k t ω
    let M1 := nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let L1 := nominalBlockL1 A B μ₀ ν ℓ
    let U := nominalBlockU ν Ubar ℓ
    let Y := nominalDesignY A B μ₀ ν ℓ
    let Z := nominalDesignZ A B μ₀ ν ℓ
    let C := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
    let cN := constCN A B ℓ cX cU cAbar cBbar cμ cν
    let cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar cμ cDeltaX cν cSigmaA' cSigmaB'
    let cW := constCW A B ℓ cX cU cAbar cBbar cμ cν
    1 - δ ≤ μ.real {ω | ‖malsEstSigma
        (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
          (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ ≤
      epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ} := by
  intro x_emp M1 L1 U Y Z C D cN cF cW
  have h2ℓ : 2 ≤ ℓ := horizon_two_le h1.horizon_le
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl 0⟩
  have : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) := ⟨Sum.inl ⟨(0, 0), le_rfl⟩⟩
  have hcN_nn : 0 ≤ cN := by
    by_contra hlt
    have hae : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hdev.lemma1_ae h1 h2 ⟨0, by omega⟩] with ω hω
      linarith [(hω.1 0 (Nat.zero_le ℓ)).2.1,
        eucNorm_nonneg (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω -
          nominalMeanTraj A B μ₀ ν 0)]
    have h0 : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  have hcF_nn : 0 ≤ cF := by
    by_contra hlt
    have hae : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hdev.lemma1_ae h1 h2 ⟨0, by omega⟩] with ω hω
      linarith [(hω.1 0 (Nat.zero_le ℓ)).2.2.2.2,
        eucNorm_nonneg (Matrix.vec
          (outerMat (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω)
            (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω) -
          ∫ ω', outerMat (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω')
            (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω') ∂μ))]
    have h0 : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  have hcW_nn : 0 ≤ cW := by
    by_contra hlt
    have hae : ∀ᵐ _ω ∂μ, False := by
      filter_upwards [hdev.lemma1_ae h1 h2 ⟨0, by omega⟩] with ω hω
      linarith [hω.2 0 (by omega),
        eucNorm_nonneg (Matrix.vec
          (outerMat (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω)
            (u ⟨0, by omega⟩ 0 ω) -
          ∫ ω', outerMat (multiRolloutState A B Abar Bbar x₀ u ⟨0, by omega⟩ 0 ω')
            (u ⟨0, by omega⟩ 0 ω') ∂μ))]
    have h0 : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
  have heSig_sq : epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ≤ (3 / 4 : ℝ) * εmax ^ 2 := by
    have h := heSigma_lt.le
    rw [etaMax_def] at h
    have h_min := le_trans h (min_le_left _ _)
    linarith
  have heSig_lin : C ≠ 0 → epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ≤
      (3 / 2 : ℝ) * εmax * Real.sqrt ((C * Cᵀ).lambdaMax * (D * Dᵀ).lambdaMax) := by
    intro hC0
    have h := heSigma_lt.le
    rw [etaMax_def] at h
    have h_min := le_trans h ((min_le_right _ _).trans (min_le_left _ _))
    rw [ite_eq_right (fun h0 ↦ absurd h0 hC0)] at h_min; linarith
  have heCD_dom : max ((1 / 3 : ℝ) * (D * Dᵀ).lambdaMin *
      epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ)
      (Real.sqrt (epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ / 3)) <
      etaCDMax A B M1 L1 U Y Z D (εmax / 2) := by
    set RD := etaCDMax A B M1 L1 U Y Z D (εmax / 2)
    have hRD_pos : 0 < RD := etaCDMax_pos A B M1 L1 U D h1.isUnit_ZZT (half_pos hεmax)
    have h := heSigma_lt
    rw [etaMax_def] at h; dsimp only at h
    have h2 :=
      lt_of_lt_of_le h ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 :=
      lt_of_lt_of_le h ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨_, hlamMin_pos, _⟩ := gram_posDef_and_eigen_pos h1.isUnit_DDT
    have heSig_nn0 := epsSigma_nonneg nr cN cF cW A B M1 L1 U Y Z C D εmax δ
    refine max_lt ?_ ?_
    · simp only [hlamMin_pos, ↓reduceIte] at h3
      rw [lt_div_iff₀ hlamMin_pos] at h3; linarith
    · simpa only [Real.sqrt_sq hRD_pos.le] using Real.sqrt_lt_sqrt (by positivity)
        (by linarith : epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ / 3 < RD ^ 2)
  obtain ⟨heSig_nn, htail_le⟩ := etaSigmaZero_epsSigma_le hnr h2ℓ h1.isUnit_ZZT h1.isUnit_DDT
    hcN_nn hcF_nn hcW_nn hεmax hδ.1 hδ.2 he0_1088 heAB_sq1088 heAB_lin1088
    heEta0_8 heDD_half heSig_sq heSig_lin heCD_dom
  rcases heSig_nn.eq_or_lt with heq0 | heSig_pos
  · have h_all0 : cN = 0 ∧ cF = 0 ∧ cW = 0 := by
      by_contra hne
      push Not at hne
      have hne' : cN ≠ 0 ∨ cF ≠ 0 ∨ cW ≠ 0 := by tauto
      have hpos := epsSigma_pos_of_ne_zero hnr (by omega : 1 ≤ ℓ) A B M1 L1 U (Y := Y) C
        h1.isUnit_ZZT h1.isUnit_DDT hεmax hδ hcN_nn hcF_nn hcW_nn hne'
      exact hpos.ne heq0
    rcases h_all0 with ⟨hcN0, hcF0, hcW0⟩
    set Emax := etaMax A B M1 L1 U Y Z C D εmax
    have hEmax_pos : 0 < Emax := etaMax_pos A B M1 L1 U C h1.isUnit_ZZT h1.isUnit_DDT hεmax
    have hnull_eps : ∀ ε : ℝ, 0 < ε → ε < Emax →
        μ {ω | ε ≤ ‖malsEstSigma
            (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
              (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
              (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
              (x_emp ω) ν Ubar)
            (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
            Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} = 0 := by
      intro ε hε_pos hε_lt
      have hprob := etaSigmaZero_prob_le hnr h1 h2 hdev hεmax hε_pos hε_lt
      have hz_tail : etaSigmaZero nr cN cF cW A B M1 L1 U Y Z C D ε εmax = 0 := by
        rw [hcN0, hcF0, hcW0]
        simp only [etaSigmaZero_def, etaCDZero_def, etaCZero_def, etaAMZero_def, etaKLZero_def,
          etaA_of_def, etaB_of_def, etaAB_of_def, etaDZero_def, etaLZero_def, deltaABZero_def,
          etaDDZero_def, gramDeltaInv_def, gramDelta0_def, gramDeltaM_def, ↓reduceIte, ite_self,
          mul_zero, add_zero]
      have h0 : μ.real {ω | ε ≤ ‖malsEstSigma
          (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
            (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
            (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
            (x_emp ω) ν Ubar)
          (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖} ≤ 0 :=
        hprob.trans hz_tail.le
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm h0 measureReal_nonneg)
    have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖malsEstSigma
        (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
          (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ <
        min (Emax / 2) (1 / ((k : ℝ) + 1)) := by
      intro k
      have hpos : 0 < min (Emax / 2) (1 / ((k : ℝ) + 1)) := by positivity
      have hlt : min (Emax / 2) (1 / ((k : ℝ) + 1)) < Emax :=
        (min_le_left _ _).trans_lt (half_lt_self hEmax_pos)
      rw [ae_iff]; simpa only [not_lt] using hnull_eps _ hpos hlt
    have hgood_ae : ∀ᵐ ω ∂μ, ‖malsEstSigma
        (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
          (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ ≤
        epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ := by
      filter_upwards [ae_all_iff.mpr hae_k] with ω hω
      have hle0 : ‖malsEstSigma
          (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
            (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
            (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
            (x_emp ω) ν Ubar)
          (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ ≤ 0 := by
        by_contra! hpos
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        exact absurd (hω k) (not_lt.mpr ((min_le_right _ _).trans hk.le))
      exact hle0.trans heSig_nn
    set G := {ω | ‖malsEstSigma
        (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
          (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ ≤
        epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ}
    have hGc0 : μ Gᶜ = 0 := ae_iff.mp hgood_ae
    exact one_sub_le_measureReal_of_bad (B := Gᶜ) (by simp)
      (by rw [Measure.real, hGc0, ENNReal.toReal_zero]; exact hδ.1.le)
  · have hprob := etaSigmaZero_prob_le hnr h1 h2 hdev hεmax heSig_pos
      (heSigma_lt.trans (etaMax_half_lt A B M1 L1 U C h1.isUnit_ZZT h1.isUnit_DDT hεmax))
    exact one_sub_le_measureReal_of_bad
      (B := {ω | epsSigma nr cN cF cW A B M1 L1 U Y Z C D εmax δ ≤ ‖malsEstSigma
        (empDesignC (ℓ := ℓ) (malsEstA (empDesignY (ℓ := ℓ) (x_emp ω))
          (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (malsEstB (empDesignY (ℓ := ℓ) (x_emp ω)) (empDesignZ (ℓ := ℓ) (x_emp ω) ν))
          (x_emp ω) ν Ubar)
        (empDesignD (ℓ := ℓ) (x_emp ω) ν Ubar) -
        Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖})
      (fun ω _ ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_total _ _)
      (hprob.trans htail_le)

private theorem thm3_rate_epsBernstein {dim ℓ nr dimMax : ℕ} {c cMax Kmax α L0 ρ u δ : ℝ}
    (h2ℓ : 2 ≤ ℓ) (hnr1 : 1 ≤ nr) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hKmax1 : 1 ≤ Kmax)
    (hdim_le : (dim : ℝ) ≤ dimMax) (hc_le : |c| ≤ cMax)
    (hL0_pos : 0 < L0) (hL0_eq : L0 = Real.log ((ℓ : ℝ) / δ))
    (hρ_eq : ρ = Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ)))
    (hα_eq : α = Real.log (Kmax * (dimMax + ℓ : ℝ) / (ℓ : ℝ)) / Real.log 2 + 1)
    (hnr_ceil : α * L0 ≤ nr) (hu_eq : u = 3 * cMax * Real.sqrt α * ρ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hdK : δ / Kmax ≤ d) :
    0 ≤ epsBernstein dim ℓ nr c d ∧ epsBernstein dim ℓ nr c d ≤ u := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hd_1, hd_log⟩ := rate_log_bound (dim := dim) h2ℓ (δ := δ) (Kdiv := Kmax) (d := d)
    hδ0 hδ1 hKmax1 hd0 hd1 hdK
  have harg_ge1 : 1 ≤ Kmax * (dim + ℓ : ℝ) / (ℓ : ℝ) := (one_le_div hℓ_pos).mpr <| by
    have h_sum : (ℓ : ℝ) ≤ (dim : ℝ) + (ℓ : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg dim)
    calc (ℓ : ℝ) = 1 * (ℓ : ℝ) := (one_mul _).symm
      _ ≤ Kmax * ((dim : ℝ) + (ℓ : ℝ)) :=
        mul_le_mul hKmax1 h_sum hℓ_pos.le (zero_le_one.trans hKmax1)
  have harg_le_Λ : Kmax * (dim + ℓ : ℝ) / (ℓ : ℝ) ≤ Kmax * (dimMax + ℓ : ℝ) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hdim_le le_rfl) (zero_le_one.trans hKmax1))
      hℓ_pos.le
  have hα_ge : Real.log (Kmax * (dim + ℓ : ℝ) / (ℓ : ℝ)) / Real.log 2 + 1 ≤ α := by
    rw [hα_eq]
    exact add_le_add
      (div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans_le harg_ge1) harg_le_Λ) hlog2.le) le_rfl
  have hα_nr : (Real.log (Kmax * (dim + ℓ : ℝ) / (ℓ : ℝ)) / Real.log 2 + 1) *
      Real.log ((ℓ : ℝ) / δ) ≤ nr := by
    rw [← hL0_eq]; exact (mul_le_mul_of_nonneg_right hα_ge hL0_pos.le).trans hnr_ceil
  obtain ⟨hnn, hle⟩ := epsBernstein_le_rate (dim := dim) hnr1 hd_1
    (add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg harg_ge1) hlog2.le) zero_lt_one)
    hd_log hα_nr
  refine ⟨hnn, hle.trans ?_⟩
  have hsq_α : Real.sqrt (Real.log (Kmax * (dim + ℓ : ℝ) / (ℓ : ℝ)) / Real.log 2 + 1) ≤
      Real.sqrt α := Real.sqrt_le_sqrt hα_ge
  have h1' : 3 * |c| ≤ 3 * cMax := mul_le_mul_of_nonneg_left hc_le (by norm_num)
  have h2' : 0 ≤ 3 * |c| := mul_nonneg (by norm_num) (abs_nonneg c)
  rw [hu_eq, hρ_eq, hL0_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1' hsq_α (Real.sqrt_nonneg _) (h2'.trans h1')) (Real.sqrt_nonneg _)

private theorem thm3_heAB_lin1088 {n m ℓ nr : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    {cN δ KZ Kmax kYZ k0Z kZZ u : ℝ}
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (hUnitZ : IsUnit (Z * Zᵀ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hKZ1 : 1 ≤ KZ) (hKmax1 : 1 ≤ Kmax) (h8704 : 8704 * KZ ≤ Kmax)
    (hKZ_eq : KZ = 9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))
    (hkYZ_eq : kYZ = 1 + ‖Y‖ + ‖Z‖)
    (hk0Z_eq : k0Z = 1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax)
    (hkZZ_eq : kZZ = max (4 * k0Z / (Z * Zᵀ).lambdaMin ^ 2)
      ((2 + (Z * Zᵀ).lambdaMin / (Z * Zᵀ).lambdaMax) / (Z * Zᵀ).lambdaMin * k0Z))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hY_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsY n ℓ nr cN d ∧ epsY n ℓ nr cN d ≤ u)
    (hu_e0Z : 8 * k0Z * u ≤ (Z * Zᵀ).lambdaMin ^ 2) (hu_YZ : kYZ * u ≤ 1)
    (hu_ZZ : kZZ * u ≤ 1) (hu_zzHalf : 2 * kZZ * u ≤ 1)
    (hu_uY : Y ≠ 0 → u ≤ min ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ * (Z * Zᵀ).lambdaMin / (kYZ + 1))
      ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ / (max kYZ kZZ + 1))) :
    Y ≠ 0 → epsAB nr cN Y Z 1 (δ / 1088) ≤
      (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
  intro hY0
  obtain ⟨_, hZmin_pos, _⟩ := gram_posDef_and_eigen_pos hUnitZ
  have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hKZ1
  have hKmax_pos : 0 < Kmax := zero_lt_one.trans_le hKmax1
  have hδK_nn : 0 ≤ δ / Kmax := div_nonneg hδ0.le hKmax_pos.le
  have hkYZ_nn : 0 ≤ kYZ := by
    rw [hkYZ_eq]; exact add_nonneg (add_nonneg zero_le_one (norm_nonneg Y)) (norm_nonneg Z)
  have hk0Z_nn : 0 ≤ k0Z := by rw [hk0Z_eq]; positivity
  have hkZZ_nn : 0 ≤ kZZ := by rw [hkZZ_eq]; exact le_trans (by positivity) (le_max_left _ _)
  have hY_max : (Y * Yᵀ).lambdaMax = ‖Y‖ ^ 2 :=
    (posSemidef_mul_transpose_self Y).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Y)
  have hZ_max : (Z * Zᵀ).lambdaMax = ‖Z‖ ^ 2 :=
    (posSemidef_mul_transpose_self Z).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Z)
  have hLZ_eq : Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) = ‖Y‖ * ‖Z‖ := by
    rw [hY_max, hZ_max, ← mul_pow]
    exact Real.sqrt_sq (mul_nonneg (norm_nonneg Y) (norm_nonneg Z))
  obtain ⟨h1_nn, h1_le⟩ := hY_sub (((δ / 1088) / 4) / 2) (by linarith only [hδ0])
    (by linarith only [hδ1]) <| by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    calc (δ / Kmax) * 2 * 4 * 1088 = 8704 * (δ / Kmax) := by ring
      _ ≤ (8704 * KZ) * (δ / Kmax) :=
        mul_le_mul_of_nonneg_right (by linarith only [hKZ1]) hδK_nn
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8704 hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  have h_eYZ_u : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((δ / 1088) / 4) ≤ kYZ * u := by
    rw [epsYZ_def]
    set e := epsY n ℓ nr cN (((δ / 1088) / 4) / 2)
    have hsq_e : e ^ 2 ≤ e := by nlinarith only [h1_nn, h1_le, hu1]
    calc e ^ 2 + (‖Y‖ + ‖Z‖) * e ≤ kYZ * e := by rw [hkYZ_eq]; linarith only [hsq_e]
      _ ≤ kYZ * u := mul_le_mul_of_nonneg_left h1_le hkYZ_nn
  have h_eZZ_u : 0 ≤ epsZZ nr cN Z 1 ((δ / 1088) / 4) ∧
      epsZZ nr cN Z 1 ((δ / 1088) / 4) ≤ kZZ * u := by
    obtain ⟨_h2n, h2l⟩ := hY_sub ((((δ / 1088) / 4) / 2) / KZ)
      (div_pos (by linarith only [hδ0]) hKZ_pos)
      ((div_le_self (by linarith only [hδ0]) hKZ1).trans (by linarith only [hδ1])) <| by
      rw [le_div_iff₀ hKZ_pos, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num),
        le_div_iff₀ (by norm_num)]
      calc (δ / Kmax) * KZ * 2 * 4 * 1088 = (8704 * KZ) * (δ / Kmax) := by ring
        _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8704 hδK_nn
        _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
    have h0n : 0 ≤ eps0 nr cN Z (((δ / 1088) / 4) / 2) := by
      rw [eps0_def]; positivity
    have h0l : eps0 nr cN Z (((δ / 1088) / 4) / 2) ≤ k0Z * u := by
      rw [eps0_def]
      set e := epsY n ℓ nr cN (((δ / 1088) / 4) / 2)
      have hsq_e : e ^ 2 ≤ e := by nlinarith only [h1_nn, h1_le, hu1]
      calc e ^ 2 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax * e ≤ k0Z * e := by
            rw [hk0Z_eq]; linarith only [hsq_e]
        _ ≤ k0Z * u := mul_le_mul_of_nonneg_left h1_le hk0Z_nn
    have hMn : 0 ≤ epsM nr cN Z (((δ / 1088) / 4) / 2) := by
      rw [epsM_def, eps0_def, ← hKZ_eq]; positivity
    have hMl : epsM nr cN Z (((δ / 1088) / 4) / 2) ≤ k0Z * u := by
      rw [epsM_def, eps0_def, ← hKZ_eq]
      set e := epsY n ℓ nr cN ((((δ / 1088) / 4) / 2) / KZ)
      have hsq_e : e ^ 2 ≤ e := by nlinarith only [_h2n, h2l, hu1]
      calc e ^ 2 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax * e ≤ k0Z * e := by
            rw [hk0Z_eq]; linarith only [hsq_e]
        _ ≤ k0Z * u := mul_le_mul_of_nonneg_left h2l hk0Z_nn
    have hu_e0Z' : 8 * (1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax) * u ≤ (Z * Zᵀ).lambdaMin ^ 2 := by
      rwa [← hk0Z_eq]
    obtain ⟨_, hzz_nn, hzzl⟩ := gramEpsInv_le_of_upper hUnitZ hu0 h0n
      (h0l.trans_eq (by rw [hk0Z_eq])) hMn (hMl.trans_eq (by rw [hk0Z_eq])) hu_e0Z'
    have hzzl' : gramEpsInv Z 1 (eps0 nr cN Z (((δ / 1088) / 4) / 2))
        (epsM nr cN Z (((δ / 1088) / 4) / 2)) ≤ kZZ * u := by
      rwa [← hk0Z_eq, ← hkZZ_eq] at hzzl
    have heZZ_eq : epsZZ nr cN Z 1 ((δ / 1088) / 4) =
        gramEpsInv Z 1 (eps0 nr cN Z (((δ / 1088) / 4) / 2))
          (epsM nr cN Z (((δ / 1088) / 4) / 2)) := by
      simp only [epsZZ_def, epsZ1_def, epsZ2_def, gramEpsInv_def, gramEps1_def, gramEps2_def]
    rw [heZZ_eq]; exact ⟨hzz_nn, hzzl'⟩
  have heYZ1 : epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((δ / 1088) / 4) ≤ 1 := h_eYZ_u.trans hu_YZ
  have heZZ1 : epsZZ nr cN Z 1 ((δ / 1088) / 4) ≤ 1 := h_eZZ_u.2.trans hu_ZZ
  have heYZ_nn : 0 ≤ epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((δ / 1088) / 4) := by
    rw [epsYZ_def]; positivity
  have heZZ_nn : 0 ≤ epsZZ nr cN Z 1 ((δ / 1088) / 4) := h_eZZ_u.1
  set eYZ := epsYZ n ℓ nr cN ‖Y‖ ‖Z‖ ((δ / 1088) / 4)
  set eZZ := epsZZ nr cN Z 1 ((δ / 1088) / 4)
  have huY' := hu_uY hY0
  have hden1 : 0 < kYZ + 1 := add_pos_of_nonneg_of_pos hkYZ_nn zero_lt_one
  have hden2 : 0 < max kYZ kZZ + 1 :=
    add_pos_of_nonneg_of_pos (le_trans hkYZ_nn (le_max_left _ _)) zero_lt_one
  have ht_1 : 3 * eYZ / (Z * Zᵀ).lambdaMin ≤
      (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
    have h1_d := huY'.trans (min_le_left _ _)
    rw [le_div_iff₀ hden1] at h1_d
    have h_kyz : kYZ * u ≤ (1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ * (Z * Zᵀ).lambdaMin := by
      nlinarith only [h1_d, hu0]
    rw [div_le_iff₀ hZmin_pos, hLZ_eq]; linarith only [h_eYZ_u, h_kyz]
  have ht_2 : 3 * eYZ ^ 2 ≤
      (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
    have hsq : eYZ ^ 2 ≤ eYZ := by nlinarith only [heYZ_nn, heYZ1]
    have h2_d := huY'.trans (min_le_right _ _)
    rw [le_div_iff₀ hden2] at h2_d
    have h_kyz : kYZ * u ≤ (1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ := by
      nlinarith only [h2_d, hu0, le_max_left kYZ kZZ]
    rw [hLZ_eq]; linarith only [hsq, h_eYZ_u, h_kyz]
  have ht_3 : 3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) * eZZ ≤
      (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
    have h2e : 2 * eZZ ≤ 1 := by linarith only [h_eZZ_u.2, hu_zzHalf]
    have hLZ_nn : 0 ≤ (3 / 2 : ℝ) * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h2e hLZ_nn
    linarith only [hmul]
  have ht_4 : 3 * eZZ ^ 2 ≤
      (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) := by
    have hsq : eZZ ^ 2 ≤ eZZ := by nlinarith only [heZZ_nn, heZZ1]
    have h3_d := huY'.trans (min_le_right _ _)
    rw [le_div_iff₀ hden2] at h3_d
    have h_kzz : kZZ * u ≤ (1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ := by
      nlinarith only [h3_d, hu0, le_max_right kYZ kZZ]
    rw [hLZ_eq]; linarith only [hsq, h_eZZ_u.2, h_kzz]
  rw [epsAB_def]; exact max_le (max_le ht_1 ht_2) (max_le ht_3 ht_4)

private theorem thm3_stage2_radii {n m ℓ nr : ℕ}
    [Nonempty (Fin n ⊕ Fin m)] [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (Cmat : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    {cN cF cW δ KZ KD Kmax kYZ k0Z kZZ kAB kC' kCD k0D kDD kSig u : ℝ}
    (hUnitZ : IsUnit (Z * Zᵀ)) (hUnitD : IsUnit (D * Dᵀ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hKZ1 : 1 ≤ KZ) (hKD1 : 1 ≤ KD) (hKmax1 : 1 ≤ Kmax)
    (h8704 : 8704 * KZ ≤ Kmax) (h8KD : 8 * KD ≤ Kmax)
    (hKZ_eq : KZ = 9 ^ (n + m) + (16 * (Z * Zᵀ).lambdaMax / (Z * Zᵀ).lambdaMin + 1) ^ (n + m))
    (hKD_eq : KD = gramCovFactor D)
    (hkYZ_eq : kYZ = 1 + ‖Y‖ + ‖Z‖)
    (hk0Z_eq : k0Z = 1 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax)
    (hkZZ_eq : kZZ = max (4 * k0Z / (Z * Zᵀ).lambdaMin ^ 2)
      ((2 + (Z * Zᵀ).lambdaMin / (Z * Zᵀ).lambdaMax) / (Z * Zᵀ).lambdaMin * k0Z))
    (hkAB_eq : kAB = max (max (3 * kYZ / (Z * Zᵀ).lambdaMin) (3 * kYZ))
      (max (3 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax) * kZZ) (3 * kZZ)))
    (hkC'_eq : kC' = (5 + 60 * ‖M1‖ + 120 * ‖M1‖ * ‖A‖ + 30 * ‖A‖ ^ 2 + 240 +
      960 * ‖A‖ ^ 2 + 15 + 45 * ‖L1‖ + 45 * ‖L1‖ * ‖B‖ + 45 * ‖L1‖ * ‖A‖ +
      15 * ‖A‖ * ‖B‖ + 135 + 135 * ‖B‖ ^ 2 + 135 * ‖A‖ ^ 2 + 15 + 20 * ‖U‖ +
      40 * ‖U‖ * ‖B‖) * max 1 kAB)
    (hkCD_eq : kCD = max (3 * max kC' 1) (max (3 * ‖D‖ * kC') (3 * ‖Cmat‖)))
    (hk0D_eq : k0D = 1 + 2 * Real.sqrt (D * Dᵀ).lambdaMax)
    (hkDD_eq : kDD = max (4 * k0D / (D * Dᵀ).lambdaMin ^ 2)
      ((2 + (D * Dᵀ).lambdaMin / (D * Dᵀ).lambdaMax) / (D * Dᵀ).lambdaMin * k0D))
    (hkSig_eq : kSig = max (max (3 * kCD / (D * Dᵀ).lambdaMin) (3 * kCD))
      (max (3 * Real.sqrt ((Cmat * Cmatᵀ).lambdaMax * (D * Dᵀ).lambdaMax) * kDD) (3 * kDD)))
    (hY_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsY n ℓ nr cN d ∧ epsY n ℓ nr cN d ≤ u)
    (hD_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsD n ℓ nr cF d ∧ epsD n ℓ nr cF d ≤ u)
    (hL_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsL n m ℓ nr cW d ∧ epsL n m ℓ nr cW d ≤ u)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hu_e0Z : 8 * k0Z * u ≤ (Z * Zᵀ).lambdaMin ^ 2) (hu_YZ : kYZ * u ≤ 1)
    (hu_ZZ : kZZ * u ≤ 1) (hu_AB_34 : kAB * u ≤ 3 / 4) (hu_C' : kC' * u ≤ 1)
    (hu_CD : kCD * u ≤ 1) (hu_e0D : 8 * k0D * u ≤ (D * Dᵀ).lambdaMin ^ 2)
    (hu_DD_half : kDD * u ≤ 1 / 2) :
    8 * eps0 nr cN Z ((δ / 1088) / 8) ≤ 1 * (Z * Zᵀ).lambdaMin ^ 2 ∧
      epsAB nr cN Y Z 1 (δ / 1088) ≤ (3 / 4 : ℝ) * 1 ^ 2 ∧
      8 * epsEta0 nr cF D ((δ / 4) / 2) ≤ 1 * (D * Dᵀ).lambdaMin ^ 2 ∧
      epsDD nr cF D 1 (δ / 4) ≤ 1 / 2 ∧
      epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ ≤ kSig * u := by
  have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hKZ1
  have hKD_pos : 0 < KD := zero_lt_one.trans_le hKD1
  have hKmax_pos : 0 < Kmax := zero_lt_one.trans_le hKmax1
  have hδK_nn : 0 ≤ δ / Kmax := div_nonneg hδ0.le hKmax_pos.le
  have hk0Z_nn : 0 ≤ k0Z := by rw [hk0Z_eq]; positivity
  have hk0D_nn : 0 ≤ k0D := by rw [hk0D_eq]; positivity
  have hkCD_nn : 0 ≤ kCD := by rw [hkCD_eq]; exact le_trans (by positivity) (le_max_left _ _)
  have hkDD_nn : 0 ≤ kDD := by rw [hkDD_eq]; exact le_trans (by positivity) (le_max_left _ _)
  have hkC'_nn : 0 ≤ kC' := by
    rw [hkC'_eq]; exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  have hu_AB : kAB * u ≤ 1 := hu_AB_34.trans (by norm_num)
  have hu_DD : kDD * u ≤ 1 := hu_DD_half.trans (by norm_num)
  have hAB_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → 8 * KZ * (δ / Kmax) ≤ d →
      0 ≤ epsAB nr cN Y Z 1 d ∧ epsAB nr cN Y Z 1 d ≤ kAB * u := by
    intro d hd0 hd1 hdK
    have hdK2 : δ / Kmax ≤ (d / 8) / KZ := by
      rw [le_div_iff₀ hKZ_pos, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact (by ring : δ / Kmax * KZ * 8 = 8 * KZ * (δ / Kmax)) ▸ hdK
    have hdK1 : δ / Kmax ≤ d / 8 :=
      hdK2.trans (div_le_self (div_pos hd0 (by norm_num)).le hKZ1)
    have hd8_pos : 0 < d / 8 := div_pos hd0 (by norm_num)
    have hd8_1 : d / 8 ≤ 1 := by linarith only [hd1]
    obtain ⟨he1_nn, he1_le⟩ := hY_sub (d / 8) hd8_pos hd8_1 hdK1
    obtain ⟨he2_nn, he2_le⟩ := hY_sub ((d / 8) / KZ) (div_pos hd8_pos hKZ_pos)
      ((div_le_self hd8_pos.le hKZ1).trans hd8_1) hdK2
    have h := (epsAB_le_of_upper hUnitZ hu0 hu1 he1_nn he1_le
      (by rwa [← hKZ_eq]) (by rwa [← hKZ_eq])
      (by rwa [← hk0Z_eq]) (by rwa [← hkYZ_eq]) (by rwa [← hk0Z_eq, ← hkZZ_eq])).2
    rw [← hk0Z_eq, ← hkYZ_eq, ← hkZZ_eq, ← hkAB_eq] at h
    exact ⟨epsAB_nonneg nr cN Y Z 1 d, h⟩
  have hAB_sub' : ∀ d : ℝ, 0 < d → d ≤ 1 → 8 * KZ * (δ / Kmax) ≤ d →
      0 ≤ epsAB nr cN Y Z 1 d ∧ epsAB nr cN Y Z 1 d ≤ max 1 kAB * u := by
    intro d hd0 hd1 hdK
    obtain ⟨hnn, hle⟩ := hAB_sub d hd0 hd1 hdK
    exact ⟨hnn, hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0)⟩
  have hu_le_maxAB : u ≤ max 1 kAB * u :=
    calc u = 1 * u := (one_mul u).symm
      _ ≤ max 1 kAB * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
  have hC_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → 544 * KZ * (δ / Kmax) ≤ d →
      0 ≤ epsC nr cN cF cW A B M1 L1 U Y Z 1 d ∧
        epsC nr cN cF cW A B M1 L1 U Y Z 1 d ≤ kC' * u := by
    intro d hd0 hd1 hdK
    have hKZ68 : 8 * KZ * (δ / Kmax) ≤ d / 68 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 68)]
      exact (by ring : 8 * KZ * (δ / Kmax) * 68 = 544 * KZ * (δ / Kmax)) ▸ hdK
    have hKZ34 : 8 * KZ * (δ / Kmax) ≤ d / 34 := hKZ68.trans (by linarith only [hd0])
    have hKZ17 : 8 * KZ * (δ / Kmax) ≤ d / 17 := hKZ68.trans (by linarith only [hd0])
    have hδK_le : δ / Kmax ≤ 8 * KZ * (δ / Kmax) :=
      calc δ / Kmax = 1 * (δ / Kmax) := (one_mul _).symm
        _ ≤ (8 * KZ) * (δ / Kmax) := mul_le_mul_of_nonneg_right (by linarith only [hKZ1]) hδK_nn
    obtain ⟨hD_nn, hD_le⟩ := hD_sub (d / 17) (div_pos hd0 (by norm_num))
      (by linarith only [hd1]) (hδK_le.trans hKZ17)
    obtain ⟨hL_nn, hL_le⟩ := hL_sub (d / 34) (div_pos hd0 (by norm_num))
      (by linarith only [hd1]) (hδK_le.trans hKZ34)
    obtain ⟨h17_nn, h17_le⟩ := hAB_sub' (d / 17) (div_pos hd0 (by norm_num))
      (by linarith only [hd1]) hKZ17
    obtain ⟨h34_nn, h34_le⟩ := hAB_sub' (d / 34) (div_pos hd0 (by norm_num))
      (by linarith only [hd1]) hKZ34
    obtain ⟨h68_nn, h68_le⟩ := hAB_sub' (d / 68) (div_pos hd0 (by norm_num))
      (by linarith only [hd1]) hKZ68
    have hmax_le1 : max 1 kAB * u ≤ 1 := by
      rw [max_mul_of_nonneg _ _ hu0]
      exact max_le (by simpa only [one_mul] using hu1) hu_AB
    obtain ⟨hnn, hle⟩ := epsC_le_of_upper A B M1 L1 U Y Z
      (mul_nonneg (le_trans zero_le_one (le_max_left 1 kAB)) hu0) hmax_le1
      hD_nn (hD_le.trans hu_le_maxAB) hL_nn (hL_le.trans hu_le_maxAB)
      h17_nn h17_le h34_nn h34_le h68_nn h68_le
    refine ⟨hnn, hle.trans_eq ?_⟩
    rw [hkC'_eq]; ring
  obtain ⟨heC4_nn, heC4_le⟩ := hC_sub ((δ / 4) / 4) (by linarith only [hδ0])
    (by linarith only [hδ1]) <| by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    calc 544 * KZ * (δ / Kmax) * 4 * 4 = (8704 * KZ) * (δ / Kmax) := by ring
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8704 hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  obtain ⟨heD4_nn, heD4_le⟩ := hD_sub ((δ / 4) / 4) (by linarith only [hδ0])
    (by linarith only [hδ1]) <| by
    have h16_le : 16 ≤ 8704 * KZ := by linarith only [hKZ1]
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    calc (δ / Kmax) * 4 * 4 = 16 * (δ / Kmax) := by ring
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right (h16_le.trans h8704) hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  obtain ⟨heCD4_nn, heCD4_le⟩ := epsCD_le_of_upper A B M1 L1 U Y Z Cmat D hu0 hkC'_nn
    heC4_nn heC4_le hu_C' heD4_nn heD4_le hu1
  have heCD4_le' : epsCD nr cN cF cW A B M1 L1 U Y Z Cmat D 1 (δ / 4) ≤ kCD * u := by
    rwa [← hkCD_eq] at heCD4_le
  obtain ⟨heD1_nn, heD1_le⟩ := hD_sub ((δ / 4) / 2) (by linarith only [hδ0])
    (by linarith only [hδ1]) <| by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    calc (δ / Kmax) * 2 * 4 = 8 * (δ / Kmax) := by ring
      _ ≤ (8 * KD) * (δ / Kmax) := mul_le_mul_of_nonneg_right (by linarith only [hKD1]) hδK_nn
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8KD hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  obtain ⟨heD2_nn, heD2_le⟩ := hD_sub (((δ / 4) / 2) / KD)
    (div_pos (by linarith only [hδ0]) hKD_pos)
    ((div_le_self (by linarith only [hδ0]) hKD1).trans (by linarith only [hδ1])) <| by
    rw [le_div_iff₀ hKD_pos, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    calc (δ / Kmax) * KD * 2 * 4 = (8 * KD) * (δ / Kmax) := by ring
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8KD hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  obtain ⟨heEta0_4, heDD4_nn, heDD4_le⟩ := epsDD_le_of_upper D hUnitD hu0 hu1
    heD1_nn heD1_le (by rwa [← hKD_eq]) (by rwa [← hKD_eq]) (by rwa [← hk0D_eq])
  have heDD4_le' : epsDD nr cF D 1 (δ / 4) ≤ kDD * u := by
    rwa [← hk0D_eq, ← hkDD_eq] at heDD4_le
  obtain ⟨_, heSig_le⟩ := epsSigma_le_of_upper A B M1 L1 U Y Z Cmat D hUnitD hu0
    hkCD_nn hkDD_nn heCD4_nn heCD4_le' hu_CD heDD4_nn heDD4_le' hu_DD
  have heSig_le' : epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ ≤ kSig * u := by
    rwa [← hkSig_eq] at heSig_le
  have he0_1088 : 8 * eps0 nr cN Z ((δ / 1088) / 8) ≤ 1 * (Z * Zᵀ).lambdaMin ^ 2 := by
    obtain ⟨_hnn, hle⟩ := hY_sub ((δ / 1088) / 8) (by linarith only [hδ0])
      (by linarith only [hδ1]) <| by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
      calc (δ / Kmax) * 8 * 1088 = 8704 * (δ / Kmax) := by ring
        _ ≤ (8704 * KZ) * (δ / Kmax) :=
          mul_le_mul_of_nonneg_right (by linarith only [hKZ1]) hδK_nn
        _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8704 hδK_nn
        _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
    rw [eps0_def]
    set e := epsY n ℓ nr cN ((δ / 1088) / 8)
    have hsq_e : e ^ 2 ≤ e := by nlinarith only [_hnn, hle, hu1]
    have h1' : e ^ 2 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax * e ≤ k0Z * u := by
      calc e ^ 2 + 2 * Real.sqrt (Z * Zᵀ).lambdaMax * e ≤ k0Z * e := by
            rw [hk0Z_eq]; linarith only [hsq_e]
        _ ≤ k0Z * u := mul_le_mul_of_nonneg_left hle hk0Z_nn
    linarith only [h1', hu_e0Z]
  obtain ⟨_, heAB1088_le⟩ := hAB_sub (δ / 1088) (by linarith only [hδ0])
    (by linarith only [hδ1]) <| by
    rw [le_div_iff₀ (by norm_num)]
    calc 8 * KZ * (δ / Kmax) * 1088 = (8704 * KZ) * (δ / Kmax) := by ring
      _ ≤ Kmax * (δ / Kmax) := mul_le_mul_of_nonneg_right h8704 hδK_nn
      _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'
  have heAB_sq1088 : epsAB nr cN Y Z 1 (δ / 1088) ≤ (3 / 4 : ℝ) * 1 ^ 2 :=
    heAB1088_le.trans (hu_AB_34.trans_eq (by ring))
  exact ⟨he0_1088, heAB_sq1088, heEta0_4, heDD4_le'.trans hu_DD_half, heSig_le'⟩

private theorem thm3_exists_constants {n m ℓ : ℕ}
    [Nonempty (Fin n ⊕ Fin m)] [Nonempty (LowerTriIdx n ⊕ LowerTriIdx m)]
    (h2ℓ : 2 ≤ ℓ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M1 : Matrix (LowerTriIdx n) (Fin ℓ) ℝ) (L1 : Matrix (Fin m × Fin n) (Fin ℓ) ℝ)
    (U : Matrix (LowerTriIdx m) (Fin ℓ) ℝ)
    (Y : Matrix (Fin n) (Fin ℓ) ℝ) (Z : Matrix (Fin n ⊕ Fin m) (Fin ℓ) ℝ)
    (Cmat : Matrix (LowerTriIdx n) (Fin ℓ) ℝ)
    (D : Matrix (LowerTriIdx n ⊕ LowerTriIdx m) (Fin ℓ) ℝ)
    (cN cF cW : ℝ) (hUnitZ : IsUnit (Z * Zᵀ)) (hUnitD : IsUnit (D * Dᵀ)) :
    ∃ C > 0, ∃ N₀ : ℝ → ℕ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ nr ≥ N₀ δ,
      1 ≤ nr ∧
      8 * eps0 nr cN Z ((δ / 1088) / 8) ≤ 1 * (Z * Zᵀ).lambdaMin ^ 2 ∧
      epsAB nr cN Y Z 1 (δ / 1088) ≤ (3 / 4 : ℝ) * 1 ^ 2 ∧
      (Y ≠ 0 → epsAB nr cN Y Z 1 (δ / 1088) ≤
        (3 / 2 : ℝ) * 1 * Real.sqrt ((Y * Yᵀ).lambdaMax * (Z * Zᵀ).lambdaMax)) ∧
      8 * epsEta0 nr cF D ((δ / 4) / 2) ≤ 1 * (D * Dᵀ).lambdaMin ^ 2 ∧
      epsDD nr cF D 1 (δ / 4) ≤ 1 / 2 ∧
      epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ <
        etaMax A B M1 L1 U Y Z Cmat D (1 / 2) ∧
      epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ ≤
        C * Real.sqrt ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / (nr : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hZmin_pos, hZmax_pos⟩ := gram_posDef_and_eigen_pos hUnitZ
  obtain ⟨_, hDmin_pos, hDmax_pos⟩ := gram_posDef_and_eigen_pos hUnitD
  set Zmin := (Z * Zᵀ).lambdaMin
  set Zmax := (Z * Zᵀ).lambdaMax
  set Dmin := (D * Dᵀ).lambdaMin
  set Dmax := (D * Dᵀ).lambdaMax
  set KZ : ℝ := 9 ^ (n + m) + (16 * Zmax / Zmin + 1) ^ (n + m)
  have hKZ1 : 1 ≤ KZ := le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num))
    (pow_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hZmax_pos.le)
      hZmin_pos.le) zero_le_one) _)
  set KD : ℝ := gramCovFactor D
  have hKD1 : 1 ≤ KD := one_le_gramCovFactor D
  have hKZ_pos : 0 < KZ := zero_lt_one.trans_le hKZ1
  have hKD_pos : 0 < KD := zero_lt_one.trans_le hKD1
  set dimMax : ℕ := max (n * (n + 1) / 2) (max (n * m) n)
  have hn_le_dim : (n : ℝ) ≤ dimMax := by
    exact_mod_cast (le_max_right (n * m) n).trans (le_max_right _ _)
  have hn2_le_dim : ((n * (n + 1) / 2 : ℕ) : ℝ) ≤ dimMax := by
    exact_mod_cast le_max_left (n * (n + 1) / 2) (max (n * m) n)
  have hnm_le_dim : ((n * m : ℕ) : ℝ) ≤ dimMax := by
    exact_mod_cast (le_max_left (n * m) n).trans (le_max_right _ _)
  set Kmax : ℝ := max (8704 * KZ) (8 * KD)
  have hKmax1 : 1 ≤ Kmax := le_trans (by linarith only [hKZ1]) (le_max_left _ _)
  set Λ : ℝ := Kmax * (dimMax + ℓ : ℝ) / (ℓ : ℝ)
  have hΛ1 : 1 ≤ Λ := (one_le_div hℓ_pos).mpr <|
    calc (ℓ : ℝ) = 1 * (ℓ : ℝ) := (one_mul _).symm
      _ ≤ Kmax * ((dimMax : ℝ) + (ℓ : ℝ)) := mul_le_mul hKmax1
          (le_add_of_nonneg_left (Nat.cast_nonneg _)) hℓ_pos.le (zero_le_one.trans hKmax1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set α : ℝ := Real.log Λ / Real.log 2 + 1
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg hΛ1) hlog2.le)
    zero_lt_one
  set cMax : ℝ := max |cN| (max |cF| |cW|)
  set Cbase : ℝ := 3 * cMax * Real.sqrt α
  have hcMax_nn : 0 ≤ cMax := le_trans (abs_nonneg cN) (le_max_left _ _)
  have hCbase_nn : 0 ≤ Cbase := mul_nonneg (mul_nonneg (by norm_num) hcMax_nn) (Real.sqrt_nonneg _)
  set kYZ : ℝ := 1 + ‖Y‖ + ‖Z‖
  set k0Z : ℝ := 1 + 2 * Real.sqrt Zmax
  set kZZ : ℝ := max (4 * k0Z / Zmin ^ 2) ((2 + Zmin / Zmax) / Zmin * k0Z)
  set LZ : ℝ := Real.sqrt ((Y * Yᵀ).lambdaMax * Zmax)
  set kAB : ℝ := max (max (3 * kYZ / Zmin) (3 * kYZ)) (max (3 * LZ * kZZ) (3 * kZZ))
  set kC : ℝ := 5 + 60 * ‖M1‖ + 120 * ‖M1‖ * ‖A‖ + 30 * ‖A‖ ^ 2 + 240 +
    960 * ‖A‖ ^ 2 + 15 + 45 * ‖L1‖ + 45 * ‖L1‖ * ‖B‖ + 45 * ‖L1‖ * ‖A‖ +
    15 * ‖A‖ * ‖B‖ + 135 + 135 * ‖B‖ ^ 2 + 135 * ‖A‖ ^ 2 + 15 + 20 * ‖U‖ + 40 * ‖U‖ * ‖B‖
  set kC' : ℝ := kC * max 1 kAB
  set kCD : ℝ := max (3 * max kC' 1) (max (3 * ‖D‖ * kC') (3 * ‖Cmat‖))
  set k0D : ℝ := 1 + 2 * Real.sqrt Dmax
  set kDD : ℝ := max (4 * k0D / Dmin ^ 2) ((2 + Dmin / Dmax) / Dmin * k0D)
  set LD : ℝ := Real.sqrt ((Cmat * Cmatᵀ).lambdaMax * Dmax)
  set kSig : ℝ := max (max (3 * kCD / Dmin) (3 * kCD)) (max (3 * LD * kDD) (3 * kDD))
  have hkYZ_pos : 0 < kYZ :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg Y)) (norm_nonneg Z)
  have hk0Z_pos : 0 < k0Z :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hk0D_pos : 0 < k0D :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hkZZ_nn : 0 ≤ kZZ :=
    le_trans (div_nonneg (mul_nonneg (by norm_num) hk0Z_pos.le) (sq_nonneg _)) (le_max_left _ _)
  have hkAB_nn : 0 ≤ kAB :=
    le_trans (mul_nonneg (by norm_num) hkZZ_nn) ((le_max_right _ _).trans (le_max_right _ _))
  have hkC_nn : 0 ≤ kC := by positivity
  have hkC'_nn : 0 ≤ kC' := mul_nonneg hkC_nn (le_trans zero_le_one (le_max_left _ _))
  have hkCD_nn : 0 ≤ kCD :=
    le_trans (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_right _ _))) (le_max_left _ _)
  have hkDD_nn : 0 ≤ kDD :=
    le_trans (div_nonneg (mul_nonneg (by norm_num) hk0D_pos.le) (sq_nonneg _)) (le_max_left _ _)
  have hkSig_nn : 0 ≤ kSig :=
    le_trans (mul_nonneg (by norm_num) hkDD_nn) ((le_max_right _ _).trans (le_max_right _ _))
  set C : ℝ := max 1 (kSig * Cbase)
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  set Emax : ℝ := etaMax A B M1 L1 U Y Z Cmat D (1 / 2)
  have hEmax_pos : 0 < Emax := etaMax_pos A B M1 L1 U Cmat hUnitZ hUnitD (by norm_num)
  set uY : ℝ := if Y = 0 then 1 else
    min ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ * Zmin / (kYZ + 1))
      ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ / (max kYZ kZZ + 1))
  have huY_pos : 0 < uY := by
    dsimp only [uY]; split_ifs with hY0
    · exact zero_lt_one
    · have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
      have hZ_max : Zmax = ‖Z‖ ^ 2 :=
        (posSemidef_mul_transpose_self Z).lambdaMax_eq_norm.trans (l2_opNorm_mul_transpose_self Z)
      have hZ_pos : 0 < ‖Z‖ := by
        have hmin_le := hZmin_pos.trans_le (isSymm_mul_transpose_self Z).lambdaMin_le_lambdaMax
        nlinarith only [hmin_le, hZ_max, norm_nonneg Z]
      have hnum : 0 < (1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ :=
        mul_pos (mul_pos (by norm_num) hY_pos) hZ_pos
      exact lt_min
        (div_pos (mul_pos hnum hZmin_pos) (add_pos_of_nonneg_of_pos hkYZ_pos.le zero_lt_one))
        (div_pos hnum
          (add_pos_of_nonneg_of_pos (le_trans hkYZ_pos.le (le_max_left _ _)) zero_lt_one))
  set u_req : ℝ := min 1 (min (Zmin ^ 2 / (8 * k0Z)) (min (1 / kYZ)
    (min (1 / (kZZ + 1)) (min ((3 / 4 : ℝ) / (kAB + 1)) (min (1 / (kC' + 1))
      (min (1 / (kCD + 1)) (min (Dmin ^ 2 / (8 * k0D)) (min ((1 / 2 : ℝ) / (kDD + 1))
        (min ((Emax / 2) / (kSig + 1)) (min uY (1 / (2 * (kZZ + 1)))))))))))))
  have hu_req_pos : 0 < u_req := by
    refine lt_min zero_lt_one (lt_min (div_pos (sq_pos_of_pos hZmin_pos) (mul_pos (by norm_num)
      hk0Z_pos)) (lt_min (one_div_pos.mpr hkYZ_pos) (lt_min (one_div_pos.mpr
      (add_pos_of_nonneg_of_pos hkZZ_nn zero_lt_one)) (lt_min (div_pos (by norm_num)
      (add_pos_of_nonneg_of_pos hkAB_nn zero_lt_one)) (lt_min (one_div_pos.mpr
      (add_pos_of_nonneg_of_pos hkC'_nn zero_lt_one)) (lt_min (one_div_pos.mpr
      (add_pos_of_nonneg_of_pos hkCD_nn zero_lt_one)) (lt_min (div_pos (sq_pos_of_pos hDmin_pos)
      (mul_pos (by norm_num) hk0D_pos)) (lt_min (div_pos (by norm_num)
      (add_pos_of_nonneg_of_pos hkDD_nn zero_lt_one)) (lt_min (div_pos (half_pos hEmax_pos)
      (add_pos_of_nonneg_of_pos hkSig_nn zero_lt_one)) (lt_min huY_pos (one_div_pos.mpr
      (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hkZZ_nn zero_lt_one)))))))))))))
  set η : ℝ := u_req / (Cbase + 1)
  have hη_pos : 0 < η := div_pos hu_req_pos (add_pos_of_nonneg_of_pos hCbase_nn zero_lt_one)
  refine ⟨C, hC_pos, fun δ ↦ max 1 (Nat.ceil (max (α * Real.log ((ℓ : ℝ) / δ))
    ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / η ^ 2))), fun δ hδ nr hnr_ge ↦ ?_⟩
  rcases hδ with ⟨hδ0, hδ1⟩
  have hnr1 : 1 ≤ nr := (le_max_left _ _).trans hnr_ge
  have hnr_pos : (0 : ℝ) < nr := Nat.cast_pos.mpr hnr1
  have hnr_ceil :
      max (α * Real.log ((ℓ : ℝ) / δ)) ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / η ^ 2) ≤ nr :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hnr_ge))
  set L0 : ℝ := Real.log ((ℓ : ℝ) / δ)
  have hL0_ge : Real.log 2 ≤ L0 := Real.log_le_log zero_lt_two <| (le_div_iff₀ hδ0).mpr <| by
    have h2' : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2ℓ
    linarith only [hδ1, h2']
  have hL0_pos : 0 < L0 := hlog2.trans_le hL0_ge
  set ρ : ℝ := Real.sqrt ((ℓ : ℝ) * L0 / (nr : ℝ))
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_le_η : ρ ≤ η := by
    have h1' := (le_max_right _ _).trans hnr_ceil
    rw [div_le_iff₀ (sq_pos_of_pos hη_pos)] at h1'
    have h2' : (ℓ : ℝ) * L0 / (nr : ℝ) ≤ η ^ 2 :=
      (div_le_iff₀ hnr_pos).mpr (h1'.trans_eq (mul_comm _ _))
    simpa only [Real.sqrt_sq hη_pos.le] using Real.sqrt_le_sqrt h2'
  set u : ℝ := Cbase * ρ
  have hu0 : 0 ≤ u := mul_nonneg hCbase_nn hρ_nn
  have hu_le_req : u ≤ u_req := by
    calc u = Cbase * ρ := rfl
      _ ≤ Cbase * η := mul_le_mul_of_nonneg_left hρ_le_η hCbase_nn
      _ = u_req * (Cbase / (Cbase + 1)) := by dsimp only [η]; ring
      _ ≤ u_req * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (add_pos_of_nonneg_of_pos hCbase_nn zero_lt_one)).mpr
            (le_add_of_nonneg_right zero_le_one)) hu_req_pos.le
      _ = u_req := mul_one u_req
  have hu_parts : u ≤ 1 ∧ u ≤ Zmin ^ 2 / (8 * k0Z) ∧ u ≤ 1 / kYZ ∧ u ≤ 1 / (kZZ + 1) ∧
      u ≤ (3 / 4 : ℝ) / (kAB + 1) ∧ u ≤ 1 / (kC' + 1) ∧ u ≤ 1 / (kCD + 1) ∧
      u ≤ Dmin ^ 2 / (8 * k0D) ∧ u ≤ (1 / 2 : ℝ) / (kDD + 1) ∧ u ≤ (Emax / 2) / (kSig + 1) ∧
      u ≤ uY ∧ u ≤ 1 / (2 * (kZZ + 1)) := by
    have h := hu_le_req
    dsimp only [u_req] at h
    simp only [le_min_iff] at h
    exact h
  have h_mul_inv_le : ∀ c x : ℝ, 0 ≤ c → 0 ≤ x → x * (c / (x + 1)) ≤ c := fun c x hc hx ↦ by
    calc x * (c / (x + 1)) = c * (x / (x + 1)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (add_pos_of_nonneg_of_pos hx zero_lt_one)).mpr
            (le_add_of_nonneg_right zero_le_one)) hc
      _ = c := mul_one c
  have hu1 : u ≤ 1 := hu_parts.1
  have hu_e0Z : 8 * k0Z * u ≤ Zmin ^ 2 := by
    have hpos : 0 < 8 * k0Z := mul_pos (by norm_num) hk0Z_pos
    have h := mul_le_mul_of_nonneg_left hu_parts.2.1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at h
  have hu_YZ : kYZ * u ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hu_parts.2.2.1 hkYZ_pos.le
    rwa [mul_one_div, div_self hkYZ_pos.ne'] at h
  have hu_ZZ : kZZ * u ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.1 hkZZ_nn).trans
      (h_mul_inv_le 1 kZZ zero_le_one hkZZ_nn)
  have hu_AB_34 : kAB * u ≤ 3 / 4 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.1 hkAB_nn).trans
      (h_mul_inv_le (3 / 4) kAB (by norm_num) hkAB_nn)
  have hu_C' : kC' * u ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.2.1 hkC'_nn).trans
      (h_mul_inv_le 1 kC' zero_le_one hkC'_nn)
  have hu_CD : kCD * u ≤ 1 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.2.2.1 hkCD_nn).trans
      (h_mul_inv_le 1 kCD zero_le_one hkCD_nn)
  have hu_e0D : 8 * k0D * u ≤ Dmin ^ 2 := by
    have hpos : 0 < 8 * k0D := mul_pos (by norm_num) hk0D_pos
    have h := mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.2.2.2.1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at h
  have hu_DD_half : kDD * u ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.2.2.2.2.1 hkDD_nn).trans
      (h_mul_inv_le (1 / 2) kDD (by norm_num) hkDD_nn)
  have hu_Sig : kSig * u ≤ Emax / 2 :=
    (mul_le_mul_of_nonneg_left hu_parts.2.2.2.2.2.2.2.2.2.1 hkSig_nn).trans
      (h_mul_inv_le (Emax / 2) kSig (half_pos hEmax_pos).le hkSig_nn)
  have hu_uY : u ≤ uY := hu_parts.2.2.2.2.2.2.2.2.2.2.1
  have hu_zzHalf : 2 * kZZ * u ≤ 1 := by
    have h := hu_parts.2.2.2.2.2.2.2.2.2.2.2
    rw [le_div_iff₀ (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hkZZ_nn zero_lt_one))] at h
    linarith only [h, hu0]
  have hB_le_u : ∀ dim : ℕ, ∀ c : ℝ, (dim : ℝ) ≤ dimMax → |c| ≤ cMax →
      ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsBernstein dim ℓ nr c d ∧ epsBernstein dim ℓ nr c d ≤ u :=
    fun dim c hdim_le hc_le d hd0 hd1 hdK ↦
      thm3_rate_epsBernstein h2ℓ hnr1 hδ0 hδ1 hKmax1 hdim_le hc_le hL0_pos rfl rfl rfl
        ((le_max_left _ _).trans hnr_ceil) rfl hd0 hd1 hdK
  have hY_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsY n ℓ nr cN d ∧ epsY n ℓ nr cN d ≤ u := fun d hd0 hd1 hdK ↦ by
    simpa only [epsY_def, epsBernstein_def] using
      hB_le_u n cN hn_le_dim (le_max_left _ _) d hd0 hd1 hdK
  have hD_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsD n ℓ nr cF d ∧ epsD n ℓ nr cF d ≤ u := fun d hd0 hd1 hdK ↦ by
    simpa only [epsD_def] using hB_le_u (n * (n + 1) / 2) cF hn2_le_dim
      ((le_max_left _ _).trans (le_max_right _ _)) d hd0 hd1 hdK
  have hL_sub : ∀ d : ℝ, 0 < d → d ≤ 1 → δ / Kmax ≤ d →
      0 ≤ epsL n m ℓ nr cW d ∧ epsL n m ℓ nr cW d ≤ u := fun d hd0 hd1 hdK ↦ by
    simpa only [epsL_def] using hB_le_u (n * m) cW hnm_le_dim
      ((le_max_right _ _).trans (le_max_right _ _)) d hd0 hd1 hdK
  obtain ⟨he0_1088, heAB_sq1088, heEta0_4, heDD4_half, heSig_le⟩ :=
    thm3_stage2_radii A B M1 L1 U Y Z Cmat D hUnitZ hUnitD
      hδ0 hδ1 hKZ1 hKD1 hKmax1 (le_max_left _ _) (le_max_right _ _)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hY_sub hD_sub hL_sub hu0 hu1 hu_e0Z hu_YZ hu_ZZ hu_AB_34 hu_C' hu_CD hu_e0D hu_DD_half
  have hu_uY' : Y ≠ 0 → u ≤ min ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ * Zmin / (kYZ + 1))
      ((1 / 2 : ℝ) * ‖Y‖ * ‖Z‖ / (max kYZ kZZ + 1)) := fun hY0 ↦ by
    have h := hu_uY; dsimp only [uY] at h; rwa [ite_eq_right (fun h0 ↦ absurd h0 hY0)] at h
  have heAB_lin1088 := thm3_heAB_lin1088 Y Z hUnitZ hδ0 hδ1 hKZ1 hKmax1
    (le_max_left _ _) rfl rfl rfl rfl hu0 hu1 hY_sub hu_e0Z hu_YZ hu_ZZ hu_zzHalf hu_uY'
  have heSig_lt : epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ < Emax :=
    heSig_le.trans_lt (hu_Sig.trans_lt (half_lt_self hEmax_pos))
  have hSig_le_Cρ : epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ ≤ C * ρ := by
    calc epsSigma nr cN cF cW A B M1 L1 U Y Z Cmat D 1 δ ≤ kSig * u := heSig_le
      _ = (kSig * Cbase) * ρ := by dsimp only [u]; ring
      _ ≤ C * ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ_nn
  exact ⟨hnr1, he0_1088, heAB_sq1088, heAB_lin1088, heEta0_4, heDD4_half, heSig_lt, hSig_le_Cρ⟩

/-- **Theorem 3 (`\label{thm:hatSigmaAB_bounded}`, `arxiv.tex`, lines 837–844)**: under
`Assumption1` and `Assumption2`, there exist a system/design constant `C > 0` and sample threshold
`N₀ : ℝ → ℕ` (independent of `nr`) such that for every `δ ∈ (0, 1)` and `nr ≥ N₀ δ`, with
probability at least `1 - δ`, the Stage-2 MALS covariance estimate satisfies
`‖[Σ̃̂'_A  Σ̃̂'_B] - [Σ̃'_A  Σ̃'_B]‖₂ ≤ C √(ℓ log(ℓ / δ) / nr)`. -/
theorem thm3_hatSigmaAB_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m ℓ : ℕ} [NeZero n] [NeZero m]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {SigmaA' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    {SigmaB' : Matrix (Fin n × Fin n) (Fin m × Fin m) ℝ}
    {μ₀ : Fin n → ℝ} {X₀ : Matrix (Fin n) (Fin n) ℝ} {ν : ℕ → Fin m → ℝ}
    {Ubar : ℕ → Matrix (Fin m) (Fin m) ℝ} {x₀ : ℕ → Ω → Fin n → ℝ}
    {u : ℕ → ℕ → Ω → Fin m → ℝ} {Abar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {Bbar : ℕ → ℕ → Ω → Matrix (Fin n) (Fin m) ℝ} {cX cU cAbar cBbar : ℝ}
    (h1 : Assumption1 μ ℓ A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar)
    (h2 : Assumption2 μ ℓ x₀ u Abar Bbar cX cU cAbar cBbar) :
    ∃ C > 0, ∃ N₀ : ℝ → ℕ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ nr ≥ N₀ δ,
      1 - δ ≤ μ.real {ω |
        ‖malsEstSigma
            (empDesignC (ℓ := ℓ)
              (malsEstA (empDesignY (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
                multiRolloutState A B Abar Bbar x₀ u k.1 t ω))
                (empDesignZ (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
                  multiRolloutState A B Abar Bbar x₀ u k.1 t ω) ν))
              (malsEstB (empDesignY (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
                multiRolloutState A B Abar Bbar x₀ u k.1 t ω))
                (empDesignZ (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
                  multiRolloutState A B Abar Bbar x₀ u k.1 t ω) ν))
              (fun k : Fin nr ↦ fun t ↦ multiRolloutState A B Abar Bbar x₀ u k.1 t ω) ν Ubar)
            (empDesignD (ℓ := ℓ) (fun k : Fin nr ↦ fun t ↦
              multiRolloutState A B Abar Bbar x₀ u k.1 t ω) ν Ubar) -
          Matrix.fromCols (tildeSigmaA' SigmaA') (tildeSigmaB' SigmaB')‖ ≤
        C * Real.sqrt ((ℓ : ℝ) * Real.log ((ℓ : ℝ) / δ) / (nr : ℝ))} := by
  have h2ℓ : 2 ≤ ℓ := horizon_two_le h1.horizon_le
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl 0⟩
  have : Nonempty (LowerTriIdx n ⊕ LowerTriIdx m) := ⟨Sum.inl ⟨(0, 0), le_rfl⟩⟩
  set M1 := nominalBlockM1 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set L1 := nominalBlockL1 A B μ₀ ν ℓ
  set U := nominalBlockU ν Ubar ℓ
  set Y := nominalDesignY A B μ₀ ν ℓ
  set Z := nominalDesignZ A B μ₀ ν ℓ
  set Cmat := nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set D := nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar ℓ
  set cN := constCN A B ℓ cX cU cAbar cBbar (2 * cX) (2 * cU)
  set cF := constCF A B SigmaA' SigmaB' ℓ cX cU cAbar cBbar (2 * cX)
    (2 * cX ^ 2) (2 * cU) (cAbar ^ 2 + ‖SigmaA'‖) (cBbar ^ 2 + ‖SigmaB'‖)
  set cW := constCW A B ℓ cX cU cAbar cBbar (2 * cX) (2 * cU)
  obtain ⟨C, hC_pos, N₀, hN₀⟩ := thm3_exists_constants h2ℓ A B M1 L1 U Y Z Cmat D cN cF cW
    h1.isUnit_ZZT h1.isUnit_DDT
  refine ⟨C, hC_pos, N₀, fun δ hδ nr hnr_ge ↦ ?_⟩
  obtain ⟨hnr1, he0, heAB_sq, heAB_lin, heEta0, heDD_half, heSig_lt, heSig_le⟩ :=
    hN₀ δ hδ nr hnr_ge
  have hprob := thm3_hatSigmaAB_bounded_explicit hnr1
    (h1.precomp (Fin.val_injective (n := nr)))
    (h2.precomp (f := fun k : Fin nr ↦ k.1))
    (h2.precomp (f := fun k : Fin nr ↦ k.1)).defaultDeviationBounds
    zero_lt_one hδ he0 heAB_sq heAB_lin heEta0 heDD_half heSig_lt
  refine hprob.trans (measureReal_mono
    (fun ω (hω : _ ≤ epsSigma _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ↦ hω.trans heSig_le)
    (measure_ne_top μ _))

/-! ### 3. Counterexamples for Appendix G Algebraic and Domain Discrepancies -/

/-- **Counterexample for Appendix G Lemma 7 (`lem:bounded_C_and_D`, lines 2883, 2886, 2889)**:
in the paper's raw quadratic perturbation bound, writing `8 * √‖A‖₂` in place of `8 * ‖A‖₂`
underestimates the linear term `8 ‖A‖₂ ‖ΔA‖₂` when `‖A‖₂ = 25 > 1`, where
`‖(A + ΔA) ⊗ (A + ΔA) - A ⊗ A‖₂ = ‖ΔA‖₂² + 2 ‖A‖₂ ‖ΔA‖₂ = 51` on `A = 25 • 1` and `ΔA = 1 • 1`
exceeds `max (4 ‖ΔA‖₂²) (8 √‖A‖₂ ‖ΔA‖₂) = 40`, whereas replacing `√‖A‖₂` by `‖A‖₂` yields a
valid upper bound `200`. -/
theorem erratum4_sqrt_norm_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (25 : ℝ) • 1
    let dA : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1
    ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ = (51 : ℝ) ∧
      max (4 * ‖dA‖ ^ 2) (8 * Real.sqrt ‖A‖ * ‖dA‖) = 40 ∧
      40 < ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ ∧
      ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ ≤ max (4 * ‖dA‖ ^ 2) (8 * ‖A‖ * ‖dA‖) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := (25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set dA : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one]
  have hA_norm : ‖A‖ = 25 := by
    rw [norm_smul, hone, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hdA_norm : ‖dA‖ = 1 := by
    rw [norm_smul, hone, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hK : (A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A =
      (51 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i; fin_cases j; fin_cases k; fin_cases l
    simp [A, dA, Matrix.kroneckerMap_apply]
    norm_num
  have honeK : ‖(1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)‖ = 1 := by
    rw [← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm, Matrix.lambdaMax_one]
  have hK_norm : ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ = 51 := by
    rw [hK, norm_smul, honeK, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hraw : max (4 * ‖dA‖ ^ 2) (8 * Real.sqrt ‖A‖ * ‖dA‖) = 40 := by
    rw [hA_norm, hdA_norm]
    have hsqrt : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hrep : max (4 * ‖dA‖ ^ 2) (8 * ‖A‖ * ‖dA‖) = 200 := by
    rw [hA_norm, hdA_norm]
    norm_num
  change ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ = (51 : ℝ) ∧
    max (4 * ‖dA‖ ^ 2) (8 * Real.sqrt ‖A‖ * ‖dA‖) = 40 ∧
    40 < ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ ∧
    ‖(A + dA) ⊗ₖ (A + dA) - A ⊗ₖ A‖ ≤ max (4 * ‖dA‖ ^ 2) (8 * ‖A‖ * ‖dA‖)
  rw [hK_norm, hraw, hrep]
  norm_num

/-- **Counterexample for Appendix G restated Theorem 3 (`thm:hatSigmaAB_bounded_restate`,
line 3503)**: when `SigmaA' = 0` and `SigmaB' = 0` (deterministic multiplicative noise, permitted
under Assumptions 1–2), `C = 0` so `λ_min(C Cᵀ) = 0`, making the first tail argument
`(1/3) λ_min(C Cᵀ) ε` equal to `0` where `η_CD(0) ≥ 1`, whereas `(D Dᵀ)` is invertible with
`λ_min(D Dᵀ) > 0` so the repaired tail with `(1/3) λ_min(D Dᵀ) ε` is nontrivial. -/
theorem erratum5_lambdaMin_C_zero_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (SigmaA' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)
      (SigmaB' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)
      (μ₀ : Fin 1 → ℝ) (X₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (ν : ℕ → Fin 1 → ℝ) (Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : Fin 1 → Ω → Fin 1 → ℝ) (u : Fin 1 → ℕ → Ω → Fin 1 → ℝ)
      (Abar : Fin 1 → ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (Bbar : Fin 1 → ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (cX cU cAbar cBbar : ℝ),
      @Assumption1 Ω (Fin 1) mΩ μ 1 1 2 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar x₀ u Abar Bbar ∧
      @Assumption2 Ω (Fin 1) mΩ μ 1 1 2 x₀ u Abar Bbar cX cU cAbar cBbar ∧
      (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2 *
        (nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2)ᵀ).lambdaMin = 0 ∧
      0 < (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2 *
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2)ᵀ).lambdaMin := by
  let μ : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure μ := inferInstance
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let SigmaA' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
  let SigmaB' : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
  let μ₀ : Fin 1 → ℝ := fun _ ↦ 1
  let X₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ν : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 1 then 1 else 0
  let Ubar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let x₀ : Fin 1 → Unit → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let u : Fin 1 → ℕ → Unit → Fin 1 → ℝ := fun _ t _ ↦ ν t
  let Abar : Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let Bbar : Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  have hμ0 : firstMomentTrajectory A B μ₀ ν 0 = fun _ ↦ 1 := rfl
  have hμ1 : firstMomentTrajectory A B μ₀ ν 1 = 0 := by
    rw [firstMomentTrajectory_eq_controlTrajectory, Matrix.controlTrajectory_succ,
      Matrix.controlTrajectory_zero]
    ext i
    simp [A, B]
  have hZ_unit : IsUnit (nominalDesignZ A B μ₀ ν 2 * (nominalDesignZ A B μ₀ ν 2)ᵀ) := by
    have hmul : nominalDesignZ A B μ₀ ν 2 * (nominalDesignZ A B μ₀ ν 2)ᵀ = 1 := by
      ext (i₁ | i₁) (i₂ | i₂) <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, nominalDesignZ_def, designZ_inl_apply,
          designZ_inr_apply, hμ0, hμ1, ν, Fin.rev]
    rw [hmul]
    exact isUnit_one
  have htX0 : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 0 = fun _ ↦ 1 := by
    ext ⟨⟨a, b⟩, _⟩; fin_cases a; fin_cases b
    have h0 : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 0 =
        P1 1 *ᵥ Matrix.vec X₀ := by
      rw [nominalRedSecTraj_def]; rfl
    rw [h0, P1_mulVec_vec, svect_apply]
    simp [X₀]
  have htX1 : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 1 = 0 := by
    ext ⟨⟨a, b⟩, _⟩; fin_cases a; fin_cases b
    have h1_step : nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 1 =
        (tildeA A + tildeSigmaA' SigmaA') *ᵥ
          (nominalRedSecTraj A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 0) +
        (tildeB B + tildeSigmaB' SigmaB') *ᵥ (inputReducedSecondMoment ν Ubar 0) +
        K_BA A B *ᵥ nominalCrossW A B μ₀ ν 0 +
        K_AB A B *ᵥ nominalCrossW' A B μ₀ ν 0 := by
      rw [nominalRedSecTraj_def]; rfl
    rw [h1_step]
    have hSA : tildeSigmaA' SigmaA' = 0 := by
      ext p q; simp [tildeSigmaA'_def, Matrix.mul_apply, SigmaA']
    have hSB : tildeSigmaB' SigmaB' = 0 := by
      ext p q; simp [tildeSigmaB'_def, Matrix.mul_apply, SigmaB']
    have htA : tildeA A = 0 := by ext p q; simp [tildeA_def, Matrix.mul_apply, A]
    have htB : tildeB B = 0 := by ext p q; simp [tildeB_def, Matrix.mul_apply, B]
    have hKBA : K_BA A B = 0 := by ext p q; simp [K_BA_def, Matrix.mul_apply, A, B]
    have hKAB : K_AB A B = 0 := by ext p q; simp [K_AB_def, Matrix.mul_apply, A, B]
    simp [htA, hSA, htB, hSB, hKBA, hKAB]
  have htU0 : inputReducedSecondMoment ν Ubar 0 = 0 := by
    ext ⟨⟨a, b⟩, _⟩; fin_cases a; fin_cases b
    rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
    simp [outerMat_apply, Ubar, ν]
  have htU1 : inputReducedSecondMoment ν Ubar 1 = fun _ ↦ 1 := by
    ext ⟨⟨a, b⟩, _⟩; fin_cases a; fin_cases b
    rw [inputReducedSecondMoment_def, P2_def, P1_mulVec_vec, svect_apply]
    simp [outerMat_apply, Ubar, ν]
  have hD_unit : IsUnit (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2 *
      (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2)ᵀ) := by
    have hmul : nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2 *
        (nominalDesignD A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2)ᵀ = 1 := by
      ext (p₁ | q₁) (p₂ | q₂)
      · rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
        fin_cases a₁; fin_cases b₁; fin_cases a₂; fin_cases b₂
        simp [Matrix.mul_apply, Fin.sum_univ_two, nominalDesignD_def, designD_inl_apply,
          htX0, htX1, Fin.rev]
      · rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, _⟩
        fin_cases a₁; fin_cases b₁; fin_cases a₂; fin_cases b₂
        simp [Matrix.mul_apply, Fin.sum_univ_two, nominalDesignD_def, designD_inl_apply,
          designD_inr_apply, htX0, htX1, htU0, htU1, Fin.rev]
      · rcases q₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
        fin_cases a₁; fin_cases b₁; fin_cases a₂; fin_cases b₂
        simp [Matrix.mul_apply, Fin.sum_univ_two, nominalDesignD_def, designD_inl_apply,
          designD_inr_apply, htX0, htX1, htU0, htU1, Fin.rev]
      · rcases q₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases q₂ with ⟨⟨a₂, b₂⟩, _⟩
        fin_cases a₁; fin_cases b₁; fin_cases a₂; fin_cases b₂
        simp [Matrix.mul_apply, Fin.sum_univ_two, nominalDesignD_def, designD_inr_apply,
          htU0, htU1, Fin.rev]
    rw [hmul]
    exact isUnit_one
  have h1 : @Assumption1 Unit (Fin 1) inferInstance μ 1 1 2 A B SigmaA' SigmaB' μ₀ X₀ ν Ubar
      x₀ u Abar Bbar :=
    { horizon_le := by decide
      init_ident := fun _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      init_integrable := fun _ ↦ integrable_const _
      init_outer_integrable := fun _ ↦ by dsimp only [x₀]; exact integrable_const _
      init_mean := fun _ ↦ by simp [μ, μ₀, x₀]
      init_secondMoment := fun _ ↦ by
        ext i j; fin_cases i; fin_cases j; simp [μ, X₀, x₀, outerMat_apply]
      noiseA_ident := fun _ _ _ _ _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      noiseB_ident := fun _ _ _ _ _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      noiseA_integrable := fun _ _ _ ↦ integrable_const _
      noiseB_integrable := fun _ _ _ ↦ integrable_const _
      noiseA_kron_integrable := fun _ _ _ ↦ by dsimp only [Abar]; exact integrable_const _
      noiseB_kron_integrable := fun _ _ _ ↦ by dsimp only [Bbar]; exact integrable_const _
      noiseA_mean_zero := fun _ _ _ ↦ by simp [μ, Abar]
      noiseB_mean_zero := fun _ _ _ ↦ by simp [μ, Bbar]
      noiseA_secondMoment := fun _ _ _ ↦ by ext ⟨i, j⟩ ⟨k, l⟩; simp [μ, SigmaA', Abar]
      noiseB_secondMoment := fun _ _ _ ↦ by ext ⟨i, j⟩ ⟨k, l⟩; simp [μ, SigmaB', Bbar]
      input_ident := fun _ _ _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      input_integrable := fun _ _ _ ↦ by dsimp only [u]; exact integrable_const _
      input_outer_integrable := fun _ _ _ ↦ by dsimp only [u]; exact integrable_const _
      input_mean := fun _ _ _ ↦ by simp [μ, u]
      input_secondMoment := fun _ t _ ↦ by ext i j; simp [μ, Ubar, u, outerMat_apply]
      rollouts_indep := ProbabilityTheory.iIndepFun.of_subsingleton
      within_rollout_indep := fun _ ↦ (iIndepFun_iff _ _ _).mpr fun s f _ ↦ by
        by_cases hmem : () ∈ ⋂ i ∈ s, f i
        · have huniv : (⋂ i ∈ s, f i) = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hmem
          have hfi : ∀ i ∈ s, f i = Set.univ := fun i hi ↦
            Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ (Set.mem_iInter₂.mp hmem) i hi
          rw [huniv, measure_univ]
          exact (Finset.prod_eq_one fun i hi ↦ by rw [hfi i hi, measure_univ]).symm
        · have hempty : (⋂ i ∈ s, f i) = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ hx ↦ hmem hx
          rw [Set.mem_iInter₂] at hmem; push Not at hmem
          rcases hmem with ⟨j, hj, hnj⟩
          have hfj : f j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ hx ↦ hnj hx
          rw [hempty, measure_empty]
          exact (Finset.prod_eq_zero hj (by rw [hfj, measure_empty])).symm
      isUnit_ZZT := hZ_unit
      isUnit_DDT := hD_unit }
  have h2 : @Assumption2 Unit (Fin 1) inferInstance μ 1 1 2 x₀ u Abar Bbar 1 1 0 0 :=
    { init_bdd := fun _ ↦ Eventually.of_forall fun _ ↦
        (sq_le_sq₀ (eucNorm_nonneg _) zero_le_one).mp
          (by rw [eucNorm_sq, Fin.sum_univ_one])
      input_bdd := fun _ t _ ↦ Eventually.of_forall fun _ ↦
        (sq_le_sq₀ (eucNorm_nonneg _) zero_le_one).mp (by
          rw [eucNorm_sq, Fin.sum_univ_one]
          by_cases ht1 : t = 1 <;> simp [u, ν, ht1])
      noiseA_bdd := fun _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp [Abar]
      noiseB_bdd := fun _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp [Bbar] }
  have hC0 : nominalDesignC A B SigmaA' SigmaB' μ₀ X₀ ν Ubar 2 = 0 := by
    rw [nominalDesignC_eq_fromCols_mul_nominalDesignD]
    have hSA : tildeSigmaA' SigmaA' = 0 := by
      ext ⟨⟨i, j⟩, _⟩ ⟨⟨k, l⟩, _⟩
      simp [tildeSigmaA'_def, Matrix.mul_apply, SigmaA']
    have hSB : tildeSigmaB' SigmaB' = 0 := by
      ext ⟨⟨i, j⟩, _⟩ ⟨⟨p, q⟩, _⟩
      simp [tildeSigmaB'_def, Matrix.mul_apply, SigmaB']
    rw [hSA, hSB]
    ext p j
    rcases p with ⟨⟨a, b⟩, _⟩; fin_cases a; fin_cases b; fin_cases j <;>
      simp [Matrix.mul_apply]
  refine ⟨Unit, inferInstance, μ, inferInstance, A, B, SigmaA', SigmaB', μ₀, X₀, ν, Ubar,
    x₀, u, Abar, Bbar, 1, 1, 0, 0, h1, h2, ?_, ?_⟩
  · simp [hC0]
  · have : Nonempty (LowerTriIdx 1 ⊕ LowerTriIdx 1) := ⟨Sum.inl ⟨(0, 0), le_rfl⟩⟩
    obtain ⟨_, hpos, _⟩ := gram_posDef_and_eigen_pos hD_unit
    exact hpos

end Papers.arxiv_2106_16078

end

end
