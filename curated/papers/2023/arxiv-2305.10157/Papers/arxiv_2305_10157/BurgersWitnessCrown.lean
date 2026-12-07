module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.Certification

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Burgers Certification Witness: 0th- and 1st-Order Bounds (`arXiv:2305.10157v1`)

Defines the concrete `2 → 2 → 1` `Real.tanh` witness network (`burgersWitnessANN`) and establishes
its 0th-order CROWN output bounds (`crownTanh_witness_bounds`) and `∂`-CROWN first-derivative
bounds (`witness_tanhFirstDerivBound_bounds`) over any sub-box `B ⊆ [0, 1] × [-1, 1]`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

/-- First hidden layer of the concrete `2 → 2 → 1` Burgers certification witness. -/
def burgersWitnessL1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1 / 4, 1 / 4], ![-1 / 4, 1 / 4]]
  bias := ![3, -3]

/-- Output layer of the concrete `2 → 2 → 1` Burgers certification witness. -/
def burgersWitnessL2 : AffineLayer 2 1 where
  weight := Matrix.of ![![1 / 20, -1 / 20]]
  bias := ![0]

/-- Two-layer chain of the concrete `2 → 2 → 1` Burgers certification witness. -/
abbrev burgersWitnessChain : ANNChain 2 1 :=
  ANNChain.cons burgersWitnessL1 (ANNChain.single burgersWitnessL2)

/-- `ANN` wrapper for `burgersWitnessChain`. -/
abbrev burgersWitnessANN : ANN := ⟨2, 1, burgersWitnessChain⟩

lemma burgersWitnessANN_dimAt_zero : burgersWitnessANN.dimAt 0 = 2 := rfl

lemma burgersWitnessANN_dimAt_one : burgersWitnessANN.dimAt 1 = 2 := rfl

lemma burgersWitnessANN_dimAt_two : burgersWitnessANN.dimAt 2 = 1 := rfl

lemma burgersWitness_fin_dim1_cases (j : Fin (burgersWitnessANN.dimAt 1)) :
    j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
  have hj : j.1 < 2 := Nat.lt_of_lt_of_eq j.isLt burgersWitnessANN_dimAt_one
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h0 | h1
  · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
  · exact Or.inr (Fin.ext h1)

lemma burgersWitnessL1_weight_abs (r c : Fin 2) :
    |burgersWitnessL1.weight r c| ≤ 1 / 4 := by
  fin_cases r <;> fin_cases c <;> norm_num [burgersWitnessL1]

lemma burgersWitnessL1_weight_sq (r c : Fin 2) :
    burgersWitnessL1.weight r c ^ 2 = 1 / 16 := by
  fin_cases r <;> fin_cases c <;> norm_num [burgersWitnessL1]

lemma burgersWitnessL1_eval (x : Fin 2 → ℝ) :
    burgersWitnessL1.eval x 0 = (1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 3 ∧
      burgersWitnessL1.eval x 1 = -(1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 - 3 := by
  simp [burgersWitnessL1, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma burgersWitnessL1_eval_bounds {x : Fin 2 → ℝ} (hx : burgersSpaceTimeBox.mem x) :
    (11 / 4 ≤ burgersWitnessL1.eval x 0 ∧ burgersWitnessL1.eval x 0 ≤ 7 / 2) ∧
      (-7 / 2 ≤ burgersWitnessL1.eval x 1 ∧ burgersWitnessL1.eval x 1 ≤ -11 / 4) := by
  change (spaceTimeBox 1 zero_le_one burgersSpatialBox).mem x at hx
  rw [mem_spaceTimeBox_iff, mem_spaceTimeDomain_iff] at hx
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx.1
  have hsp_lo : burgersSpatialBox.lo 0 = -1 := rfl
  have hsp_hi : burgersSpatialBox.hi 0 = 1 := rfl
  have hx1_raw := hx.2 0
  rw [hsp_lo, hsp_hi] at hx1_raw
  change -1 ≤ x 1 ∧ x 1 ≤ 1 at hx1_raw
  have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx1_raw
  have hev := burgersWitnessL1_eval x
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma burgersWitness_outputWeight :
    outputWeightMatrix burgersWitnessANN 0 ⟨0, by decide⟩ = 1 / 20 ∧
      outputWeightMatrix burgersWitnessANN 0 ⟨1, by decide⟩ = -1 / 20 := by
  refine ⟨(outputWeightMatrix_apply burgersWitnessANN 0 ⟨0, by decide⟩).trans ?_,
    (outputWeightMatrix_apply burgersWitnessANN 0 ⟨1, by decide⟩).trans ?_⟩
  · simp [burgersWitnessANN, burgersWitnessChain, burgersWitnessL2]
  · simp [burgersWitnessANN, burgersWitnessChain, burgersWitnessL2]

lemma burgersWitness_realize_eval (x : Fin 2 → ℝ) :
    burgersWitnessChain.realize Real.tanh x 0 =
      (1 / 20 : ℝ) * Real.tanh (burgersWitnessL1.eval x 0) -
        (1 / 20 : ℝ) * Real.tanh (burgersWitnessL1.eval x 1) := by
  change (burgersWitnessL2.eval (multidimAct Real.tanh (burgersWitnessL1.eval x))) 0 = _
  simp only [burgersWitnessL2, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, multidimAct_apply]
  ring

lemma burgersWitnessL1_mulVec_single :
    burgersWitnessL1.weight *ᵥ Pi.single 0 1 = ![1 / 4, -1 / 4] ∧
      burgersWitnessL1.weight *ᵥ Pi.single 1 1 = ![1 / 4, 1 / 4] := by
  constructor <;>
  · ext j; fin_cases j <;> simp [burgersWitnessL1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma burgersWitnessL2_mulVec (v : Fin 2 → ℝ) :
    (burgersWitnessL2.weight *ᵥ v) 0 = (1 / 20 : ℝ) * v 0 - (1 / 20 : ℝ) * v 1 := by
  simp only [burgersWitnessL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma posPart_sub_negPart_witness (a : ℝ) :
    NumericalAnalysis.posPart a - NumericalAnalysis.negPart a = |a| := by
  rcases le_total a 0 with ha | ha
  · rw [NumericalAnalysis.posPart_of_nonpos ha, NumericalAnalysis.negPart_of_nonpos ha,
      abs_of_nonpos ha, zero_sub]
  · rw [NumericalAnalysis.posPart_of_nonneg ha, NumericalAnalysis.negPart_of_nonneg ha,
      abs_of_nonneg ha, sub_zero]

lemma witness_abs_posPart_mul_add_negPart_mul_le {a b c M B : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ B) (hc : |c| ≤ B) (hB : 0 ≤ B) :
    |NumericalAnalysis.posPart a * b + NumericalAnalysis.negPart a * c| ≤ M * B := by
  have hp : 0 ≤ NumericalAnalysis.posPart a := NumericalAnalysis.posPart_nonneg a
  have hn : NumericalAnalysis.negPart a ≤ 0 := NumericalAnalysis.negPart_nonpos a
  calc |NumericalAnalysis.posPart a * b + NumericalAnalysis.negPart a * c|
      ≤ |NumericalAnalysis.posPart a * b| + |NumericalAnalysis.negPart a * c| := abs_add_le _ _
    _ = NumericalAnalysis.posPart a * |b| + (-NumericalAnalysis.negPart a) * |c| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonpos hn]
    _ ≤ NumericalAnalysis.posPart a * B + (-NumericalAnalysis.negPart a) * B :=
          add_le_add (mul_le_mul_of_nonneg_left hb hp)
            (mul_le_mul_of_nonneg_left hc (neg_nonneg.mpr hn))
    _ = |a| * B := by rw [← add_mul, ← sub_eq_add_neg, posPart_sub_negPart_witness]
    _ ≤ M * B := mul_le_mul_of_nonneg_right ha hB

lemma witness_secantLine_mem_Icc {f : ℝ → ℝ} {l u y a b : ℝ}
    (hf : ∀ z ∈ Set.Icc l u, a ≤ f z ∧ f z ≤ b) (hy : y ∈ Set.Icc l u) :
    a ≤ (secantLine f l u).eval y ∧ (secantLine f l u).eval y ≤ b := by
  by_cases heq : u = l
  · rw [secantLine_eq_of_eq f heq, AffineFun.eval_mk, zero_mul, zero_add]
    exact hf l ⟨le_rfl, heq ▸ le_rfl⟩
  · have hlt : l < u := lt_of_le_of_ne (le_trans hy.1 hy.2) (Ne.symm heq)
    have ht0 : 0 ≤ (y - l) / (u - l) := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
    have ht1 : 0 ≤ 1 - (y - l) / (u - l) :=
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy.2]))
    have hfl := hf l ⟨le_rfl, hlt.le⟩
    have hfu := hf u ⟨hlt.le, le_rfl⟩
    rw [secantLine_eval_eq_combo f heq y]
    exact ⟨by nlinarith, by nlinarith⟩

lemma witness_tangentLine_abs_le {f f' : ℝ → ℝ} {d y A B C : ℝ}
    (hf : |f d| ≤ A) (hf' : |f' d| ≤ B) (hy : |y - d| ≤ C) (hB : 0 ≤ B) :
    |(tangentLine f f' d).eval y| ≤ A + B * C := by
  rw [tangentLine_eval]
  refine le_trans (abs_add_le _ _) (add_le_add hf ?_)
  rw [abs_mul]
  exact mul_le_mul hf' hy (abs_nonneg _) hB

private lemma witness_two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma tanhDerivInflectPos_lt_one_cert : tanhDerivInflectPos < 1 := by
  have h1 : (1 / Real.sqrt 3 : ℝ) < 3 / 5 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hs : (5 / 3 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have he : (2 : ℝ) < Real.exp 1 := witness_two_lt_exp_one
  have hinv_eq : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'
  have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hth1 : (3 / 5 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hden : 0 < (Real.exp 1 + (Real.exp 1)⁻¹) / 2 := by positivity
    rw [lt_div_iff₀ hden]; nlinarith
  exact Real.tanh_strictMono.lt_iff_lt.mp (by rw [tanh_tanhDerivInflectPos]; linarith)

lemma witness_concretize_bounds_of_pointwise {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn)
    (B : IntervalBox dIn) {f : (Fin dIn → ℝ) → Fin dOut → ℝ}
    (hsound : Ab.IsSoundOn f {y | B.mem y}) {j : Fin dOut} {L U : ℝ}
    (hpt : ∀ y, B.mem y → L ≤ Ab.lowerEval y j ∧ Ab.upperEval y j ≤ U) :
    L ≤ (Ab.concretize B).lo j ∧ (Ab.concretize B).hi j ≤ U := by
  refine ⟨?_, ?_⟩
  · rw [AffineVecBound.concretize_lo, ← B.dotProduct_minWitness_add (Ab.matL j) (Ab.biasL j),
      ← Ab.lowerEval_apply]
    exact (hpt _ (B.minWitness_mem _)).1
  · rw [AffineVecBound.concretize_hi_eq B Ab hsound j,
      ← B.dotProduct_maxWitness_add (Ab.matU j) (Ab.biasU j), ← Ab.upperEval_apply]
    exact (hpt _ (B.maxWitness_mem _)).2

lemma witness_preAct_zero_linBounds (B : IntervalBox 2) (x : Fin 2 → ℝ)
    (j : Fin (burgersWitnessANN.dimAt 1)) :
    let P := PreActivationBounds.ofCrownTanh burgersWitnessANN B
    (P.linBounds 0).lowerEval x j =
        burgersWitnessL1.eval x (j.cast burgersWitnessANN_dimAt_one) ∧
      (P.linBounds 0).upperEval x j =
        burgersWitnessL1.eval x (j.cast burgersWitnessANN_dimAt_one) := by
  intro P
  have hP : P.linBounds 0 = (AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep
      (burgersWitnessChain.layerAt 0) := by
    rw [PreActivationBounds.ofCrownTanh_linBounds, crownPreActBound_def, crownBackprop_zero]
  rw [hP]
  have hlo := congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_lowerEval
    (burgersWitnessChain.layerAt 0) x) j
  have hhi := congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_upperEval
    (burgersWitnessChain.layerAt 0) x) j
  rw [AffineVecBound.id_lowerEval] at hlo
  rw [AffineVecBound.id_upperEval] at hhi
  exact ⟨hlo, hhi⟩

lemma witness_preAct_zero_box_bounds {B : IntervalBox 2}
    (hsub : ∀ y, B.mem y → burgersSpaceTimeBox.mem y) :
    let box0 := (PreActivationBounds.ofCrownTanh burgersWitnessANN B).boxBounds 0
    let i₀ : Fin (burgersWitnessANN.dimAt 1) := ⟨0, by decide⟩
    let i₁ : Fin (burgersWitnessANN.dimAt 1) := ⟨1, by decide⟩
    (11 / 4 ≤ box0.lo i₀ ∧ box0.hi i₀ ≤ 7 / 2) ∧
      (-7 / 2 ≤ box0.lo i₁ ∧ box0.hi i₁ ≤ -11 / 4) := by
  dsimp only
  let i₀ : Fin (burgersWitnessANN.dimAt 1) := ⟨0, by decide⟩
  let i₁ : Fin (burgersWitnessANN.dimAt 1) := ⟨1, by decide⟩
  let Ab0 : AffineVecBound (burgersWitnessChain.dimAt 1) 2 :=
    (AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep (burgersWitnessChain.layerAt 0)
  have hsound0 : Ab0.IsSoundOn (fun y j ↦ burgersWitnessL1.eval y
      (j.cast burgersWitnessANN_dimAt_one)) {y | B.mem y} := by
    intro y _ j
    have hlo := congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_lowerEval
      (burgersWitnessChain.layerAt 0) y) j
    have hhi := congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_upperEval
      (burgersWitnessChain.layerAt 0) y) j
    rw [AffineVecBound.id_lowerEval] at hlo
    rw [AffineVecBound.id_upperEval] at hhi
    exact ⟨le_of_eq hlo, le_of_eq hhi.symm⟩
  have hpt : ∀ (j : Fin (burgersWitnessANN.dimAt 1)) (L U : ℝ),
      (∀ y, B.mem y → L ≤ burgersWitnessL1.eval y (j.cast burgersWitnessANN_dimAt_one) ∧
        burgersWitnessL1.eval y (j.cast burgersWitnessANN_dimAt_one) ≤ U) →
      L ≤ (Ab0.concretize B).lo j ∧ (Ab0.concretize B).hi j ≤ U := fun j L U hlu ↦
    witness_concretize_bounds_of_pointwise Ab0 B hsound0 (fun y hy ↦ by
      have hlo : Ab0.lowerEval y j = (burgersWitnessChain.layerAt 0).eval y j := by
        rw [← AffineVecBound.id_lowerEval ((burgersWitnessChain.layerAt 0).eval y)]
        exact congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_lowerEval
          (burgersWitnessChain.layerAt 0) y) j
      have hhi : Ab0.upperEval y j = (burgersWitnessChain.layerAt 0).eval y j := by
        rw [← AffineVecBound.id_upperEval ((burgersWitnessChain.layerAt 0).eval y)]
        exact congrFun ((AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep_upperEval
          (burgersWitnessChain.layerAt 0) y) j
      exact ⟨by rw [hlo]; exact (hlu y hy).1, by rw [hhi]; exact (hlu y hy).2⟩)
  have hbox_eq : (PreActivationBounds.ofCrownTanh burgersWitnessANN B).boxBounds 0 =
      Ab0.concretize B := by
    rw [PreActivationBounds.ofCrownTanh_boxBounds, crownPreActBox_zero]; rfl
  rw [hbox_eq]
  exact ⟨hpt i₀ _ _ (fun y hy ↦ (burgersWitnessL1_eval_bounds (hsub y hy)).1),
    hpt i₁ _ _ (fun y hy ↦ (burgersWitnessL1_eval_bounds (hsub y hy)).2)⟩

private lemma actStep_lowerEval_apply {dOut dMid : ℕ} {σ : ℝ → ℝ}
    (Ab : AffineVecBound dOut dMid) (B : IntervalBox dMid)
    (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (y : Fin dMid → ℝ) (i : Fin dOut) :
    (Ab.actStep B R).lowerEval y i =
      (∑ j : Fin dMid, (NumericalAnalysis.posPart (Ab.matL i j) * (R j).lower.eval (y j) +
        NumericalAnalysis.negPart (Ab.matL i j) * (R j).upper.eval (y j))) + Ab.biasL i := by
  rw [AffineVecBound.lowerEval_apply, dotProduct, AffineVecBound.actStep_biasL_apply]
  have hdot : ∑ j : Fin dMid, (Ab.actStep B R).matL i j * y j =
      (∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matL i j) * ((R j).lower.slope * y j)) +
        (∑ j : Fin dMid,
          NumericalAnalysis.negPart (Ab.matL i j) * ((R j).upper.slope * y j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AffineVecBound.actStep_matL_apply]; ring
  have hrhs : ∑ j : Fin dMid,
      (NumericalAnalysis.posPart (Ab.matL i j) * (R j).lower.eval (y j) +
        NumericalAnalysis.negPart (Ab.matL i j) * (R j).upper.eval (y j)) =
      ((∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matL i j) * ((R j).lower.slope * y j)) +
        (∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matL i j) * (R j).lower.intercept)) +
        ((∑ j : Fin dMid,
          NumericalAnalysis.negPart (Ab.matL i j) * ((R j).upper.slope * y j)) +
          (∑ j : Fin dMid,
            NumericalAnalysis.negPart (Ab.matL i j) * (R j).upper.intercept)) := by
    simp only [AffineFun.eval_def, mul_add, Finset.sum_add_distrib]
  rw [hdot, hrhs]; ring

private lemma actStep_upperEval_apply {dOut dMid : ℕ} {σ : ℝ → ℝ}
    (Ab : AffineVecBound dOut dMid) (B : IntervalBox dMid)
    (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (y : Fin dMid → ℝ) (i : Fin dOut) :
    (Ab.actStep B R).upperEval y i =
      (∑ j : Fin dMid, (NumericalAnalysis.posPart (Ab.matU i j) * (R j).upper.eval (y j) +
        NumericalAnalysis.negPart (Ab.matU i j) * (R j).lower.eval (y j))) + Ab.biasU i := by
  rw [AffineVecBound.upperEval_apply, dotProduct, AffineVecBound.actStep_biasU_apply]
  have hdot : ∑ j : Fin dMid, (Ab.actStep B R).matU i j * y j =
      (∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matU i j) * ((R j).upper.slope * y j)) +
        (∑ j : Fin dMid,
          NumericalAnalysis.negPart (Ab.matU i j) * ((R j).lower.slope * y j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AffineVecBound.actStep_matU_apply]; ring
  have hrhs : ∑ j : Fin dMid,
      (NumericalAnalysis.posPart (Ab.matU i j) * (R j).upper.eval (y j) +
        NumericalAnalysis.negPart (Ab.matU i j) * (R j).lower.eval (y j)) =
      ((∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matU i j) * ((R j).upper.slope * y j)) +
        (∑ j : Fin dMid, NumericalAnalysis.posPart (Ab.matU i j) * (R j).upper.intercept)) +
        ((∑ j : Fin dMid,
          NumericalAnalysis.negPart (Ab.matU i j) * ((R j).lower.slope * y j)) +
          (∑ j : Fin dMid,
            NumericalAnalysis.negPart (Ab.matU i j) * (R j).lower.intercept)) := by
    simp only [AffineFun.eval_def, mul_add, Finset.sum_add_distrib]
  rw [hdot, hrhs]; ring

private lemma crownTanhRelaxation_pos_bounds {l u y : ℝ} (hl0 : 0 < l) (hlu : l ≤ u)
    (hw : u - l ≤ 2) (hy : y ∈ Set.Icc l u) :
    (0 ≤ (crownTanhRelaxation l u hlu).lower.eval y ∧
      (crownTanhRelaxation l u hlu).lower.eval y ≤ 1) ∧
    (0 ≤ (crownTanhRelaxation l u hlu).upper.eval y ∧
      (crownTanhRelaxation l u hlu).upper.eval y ≤ 2) := by
  have hlo : (crownTanhRelaxation l u hlu).lower = secantLine Real.tanh l u :=
    crownTanhRelaxation_lower_of_pos hl0 hlu
  have hup : (crownTanhRelaxation l u hlu).upper =
      tangentLine Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) ((l + u) / 2) :=
    crownTanhRelaxation_upper_of_pos hl0 hlu
  have hsec := witness_secantLine_mem_Icc (f := Real.tanh) (a := 0) (b := 1)
    (fun z hz ↦ ⟨Real.tanh_nonneg (le_trans hl0.le hz.1), (Real.tanh_lt_one z).le⟩) hy
  have hup_lo : 0 ≤ (crownTanhRelaxation l u hlu).upper.eval y :=
    le_trans (Real.tanh_nonneg (le_trans hl0.le hy.1))
      ((crownTanhRelaxation l u hlu).le_upper y hy)
  set d := (l + u) / 2
  have hd_abs : |Real.tanh d| ≤ 1 :=
    abs_le.mpr ⟨(Real.neg_one_lt_tanh d).le, (Real.tanh_lt_one d).le⟩
  have hd'_pos : 0 ≤ 1 - Real.tanh d ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  have hd'_abs : |1 - Real.tanh d ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (Real.tanh d)]⟩
  have hyd : |y - d| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [d]; linarith [hy.1], by dsimp [d]; linarith [hy.2]⟩
  have htan := witness_tangentLine_abs_le (f := Real.tanh) (f' := fun t ↦ 1 - Real.tanh t ^ 2)
    hd_abs hd'_abs hyd zero_le_one
  rw [hlo, hup]
  exact ⟨hsec, ⟨hup ▸ hup_lo, le_trans (le_abs_self _) (by linarith)⟩⟩

private lemma crownTanhRelaxation_neg_bounds {l u y : ℝ} (hu0 : u < 0) (hlu : l ≤ u)
    (hw : u - l ≤ 2) (hy : y ∈ Set.Icc l u) :
    (-2 ≤ (crownTanhRelaxation l u hlu).lower.eval y ∧
      (crownTanhRelaxation l u hlu).lower.eval y ≤ 0) ∧
    (-1 ≤ (crownTanhRelaxation l u hlu).upper.eval y ∧
      (crownTanhRelaxation l u hlu).upper.eval y ≤ 0) := by
  have hlo : (crownTanhRelaxation l u hlu).lower =
      tangentLine Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) ((l + u) / 2) :=
    crownTanhRelaxation_lower_of_nonpos hu0.le hlu
  have hup : (crownTanhRelaxation l u hlu).upper = secantLine Real.tanh l u :=
    crownTanhRelaxation_upper_of_nonpos hu0.le hlu
  have hsec := witness_secantLine_mem_Icc (f := Real.tanh) (a := -1) (b := 0)
    (fun z hz ↦ ⟨(Real.neg_one_lt_tanh z).le,
      (Real.tanh_neg_iff.mpr (lt_of_le_of_lt hz.2 hu0)).le⟩) hy
  have hlo_hi : (crownTanhRelaxation l u hlu).lower.eval y ≤ 0 :=
    le_trans ((crownTanhRelaxation l u hlu).lower_le y hy)
      (Real.tanh_neg_iff.mpr (lt_of_le_of_lt hy.2 hu0)).le
  set d := (l + u) / 2
  have hd_abs : |Real.tanh d| ≤ 1 :=
    abs_le.mpr ⟨(Real.neg_one_lt_tanh d).le, (Real.tanh_lt_one d).le⟩
  have hd'_pos : 0 ≤ 1 - Real.tanh d ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  have hd'_abs : |1 - Real.tanh d ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (Real.tanh d)]⟩
  have hyd : |y - d| ≤ 1 :=
    abs_le.mpr ⟨by dsimp [d]; linarith [hy.1], by dsimp [d]; linarith [hy.2]⟩
  have htan := witness_tangentLine_abs_le (f := Real.tanh) (f' := fun t ↦ 1 - Real.tanh t ^ 2)
    hd_abs hd'_abs hyd zero_le_one
  rw [hlo, hup]
  exact ⟨⟨le_trans (by linarith) (neg_abs_le _), hlo ▸ hlo_hi⟩, hsec⟩

lemma crownTanh_witness_bounds {B : IntervalBox 2}
    (hsub : ∀ y, B.mem y → burgersSpaceTimeBox.mem y) :
    (∀ x : Fin 2 → ℝ, B.mem x →
      0 ≤ (crownTanhANN burgersWitnessANN B).lowerEval x 0 ∧
      (crownTanhANN burgersWitnessANN B).lowerEval x 0 ≤ 1 / 5 ∧
      0 ≤ (crownTanhANN burgersWitnessANN B).upperEval x 0 ∧
      (crownTanhANN burgersWitnessANN B).upperEval x 0 ≤ 1 / 5) ∧
    (0 ≤ ((crownTanhANN burgersWitnessANN B).concretize B).lo 0 ∧
      ((crownTanhANN burgersWitnessANN B).concretize B).hi 0 ≤ 1 / 5) := by
  have hbox0 := witness_preAct_zero_box_bounds hsub
  set boxes := crownPreActBox burgersWitnessANN.chain Real.tanh crownTanhRelaxation B
  have hboxes_eq : (PreActivationBounds.ofCrownTanh burgersWitnessANN B).boxBounds 0 = boxes 0 := by
    rw [PreActivationBounds.ofCrownTanh_boxBounds]
  rw [hboxes_eq] at hbox0
  set Ab₂ : AffineVecBound 1 (burgersWitnessANN.chain.dimAt (1 + 1)) :=
    ((AffineVecBound.id (burgersWitnessANN.chain.dimAt (1 + 1))).castOut
      burgersWitnessANN.chain.dimAt_length_sub_one_add_one.symm)
  set Ab₁ : AffineVecBound 1 (burgersWitnessANN.chain.dimAt 1) :=
    (Ab₂.affineStep (burgersWitnessANN.chain.layerAt 1)).actStep (boxes 0)
      (fun i ↦ crownTanhRelaxation ((boxes 0).lo i) ((boxes 0).hi i) ((boxes 0).le i))
  have hAb_eq : crownTanhANN burgersWitnessANN B =
      Ab₁.affineStep (burgersWitnessANN.chain.layerAt 0) := by
    erw [crownTanhANN_def, crownANNAuto_def, crownANN_def, crownChain_def]
    change crownBackprop burgersWitnessANN.chain Real.tanh boxes crownTanhRelaxation (0 + 1) Ab₂ =
      Ab₁.affineStep (burgersWitnessANN.chain.layerAt 0)
    rw [crownBackprop_succ, crownBackprop_zero]
  have hAb₂_matL : Ab₂.matL 0 ⟨0, by decide⟩ = 1 :=
    (AffineVecBound.castOut_matL_apply _ _ 0 _).trans (by
      rw [AffineVecBound.id_matL]
      change (1 : Matrix (Fin (burgersWitnessANN.chain.dimAt (1 + 1)))
        (Fin (burgersWitnessANN.chain.dimAt (1 + 1))) ℝ) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1
      exact Matrix.one_apply_eq _)
  have hAb₂_matU : Ab₂.matU 0 ⟨0, by decide⟩ = 1 :=
    (AffineVecBound.castOut_matU_apply _ _ 0 _).trans (by
      rw [AffineVecBound.id_matU]
      change (1 : Matrix (Fin (burgersWitnessANN.chain.dimAt (1 + 1)))
        (Fin (burgersWitnessANN.chain.dimAt (1 + 1))) ℝ) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1
      exact Matrix.one_apply_eq _)
  have hAb₂_biasL : Ab₂.biasL 0 = 0 :=
    (AffineVecBound.castOut_biasL_apply _ _ 0).trans (congrFun (AffineVecBound.id_biasL _) _)
  have hAb₂_biasU : Ab₂.biasU 0 = 0 :=
    (AffineVecBound.castOut_biasU_apply _ _ 0).trans (congrFun (AffineVecBound.id_biasU _) _)
  have hsum2 : ∀ f : Fin (burgersWitnessANN.chain.dimAt 2) → ℝ,
      (∑ r, f r) = f ⟨0, by decide⟩ := fun f ↦ by
    have h := Equiv.sum_comp (finCongr burgersWitnessANN_dimAt_two.symm) f
    rw [Fin.sum_univ_one] at h
    exact h.symm
  have hAb₂L : (Ab₂.affineStep (burgersWitnessANN.chain.layerAt 1)).matL 0 =
      fun j ↦ burgersWitnessL2.weight 0 (j.cast burgersWitnessANN_dimAt_one) := by
    ext j
    refine (congrArg (fun M : Matrix (Fin 1) (Fin (burgersWitnessANN.chain.dimAt 1)) ℝ ↦ M 0 j)
      (Ab₂.affineStep_matL (burgersWitnessANN.chain.layerAt 1))).trans ?_
    rw [Matrix.mul_apply, hsum2, hAb₂_matL, one_mul]; rfl
  have hAb₂U : (Ab₂.affineStep (burgersWitnessANN.chain.layerAt 1)).matU 0 =
      fun j ↦ burgersWitnessL2.weight 0 (j.cast burgersWitnessANN_dimAt_one) := by
    ext j
    refine (congrArg (fun M : Matrix (Fin 1) (Fin (burgersWitnessANN.chain.dimAt 1)) ℝ ↦ M 0 j)
      (Ab₂.affineStep_matU (burgersWitnessANN.chain.layerAt 1))).trans ?_
    rw [Matrix.mul_apply, hsum2, hAb₂_matU, one_mul]; rfl
  have hAb₂b : (Ab₂.affineStep (burgersWitnessANN.chain.layerAt 1)).biasL 0 = 0 ∧
      (Ab₂.affineStep (burgersWitnessANN.chain.layerAt 1)).biasU 0 = 0 := by
    have h0 : (burgersWitnessANN.chain.layerAt 1).bias = 0 := by
      ext i; fin_cases i; simp [burgersWitnessANN, burgersWitnessChain, burgersWitnessL2]
    refine ⟨?_, ?_⟩
    · refine (congrFun (Ab₂.affineStep_biasL (burgersWitnessANN.chain.layerAt 1)) 0).trans ?_
      rw [h0, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add, hAb₂_biasL]
    · refine (congrFun (Ab₂.affineStep_biasU (burgersWitnessANN.chain.layerAt 1)) 0).trans ?_
      rw [h0, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add, hAb₂_biasU]
  let i₀ : Fin (burgersWitnessANN.chain.dimAt 1) := ⟨0, by decide⟩
  let i₁ : Fin (burgersWitnessANN.chain.dimAt 1) := ⟨1, by decide⟩
  have hsum1 : ∀ f : Fin (burgersWitnessANN.chain.dimAt 1) → ℝ,
      (∑ j, f j) = f i₀ + f i₁ := fun f ↦ by
    have h := Equiv.sum_comp (finCongr burgersWitnessANN_dimAt_one.symm) f
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hpt : ∀ x : Fin 2 → ℝ, B.mem x →
      0 ≤ (crownTanhANN burgersWitnessANN B).lowerEval x 0 ∧
      (crownTanhANN burgersWitnessANN B).lowerEval x 0 ≤ 1 / 5 ∧
      0 ≤ (crownTanhANN burgersWitnessANN B).upperEval x 0 ∧
      (crownTanhANN burgersWitnessANN B).upperEval x 0 ≤ 1 / 5 := by
    intro x hx
    have hy0_box : (boxes 0).mem (burgersWitnessANN.chain.preAct Real.tanh 0 x) :=
      crownPreActBox_sound burgersWitnessANN.chain Real.tanh crownTanhRelaxation B 0 hx
    rw [ANNChain.preAct_zero] at hy0_box
    have hb0 : 11 / 4 ≤ (boxes 0).lo i₀ ∧ (boxes 0).hi i₀ ≤ 7 / 2 := hbox0.1
    have hb1 : -7 / 2 ≤ (boxes 0).lo i₁ ∧ (boxes 0).hi i₁ ≤ -11 / 4 := hbox0.2
    have hr0 := crownTanhRelaxation_pos_bounds (by linarith [hb0.1]) ((boxes 0).le i₀)
      (by linarith [hb0.1, hb0.2]) (hy0_box i₀)
    have hr1 := crownTanhRelaxation_neg_bounds (by linarith [hb1.2]) ((boxes 0).le i₁)
      (by linarith [hb1.1, hb1.2]) (hy0_box i₁)
    have hlo_eval : (crownTanhANN burgersWitnessANN B).lowerEval x 0 =
        Ab₁.lowerEval ((burgersWitnessANN.chain.layerAt 0).eval x) 0 := by
      rw [hAb_eq]
      exact congrFun (Ab₁.affineStep_lowerEval (burgersWitnessANN.chain.layerAt 0) x) 0
    have hhi_eval : (crownTanhANN burgersWitnessANN B).upperEval x 0 =
        Ab₁.upperEval ((burgersWitnessANN.chain.layerAt 0).eval x) 0 := by
      rw [hAb_eq]
      exact congrFun (Ab₁.affineStep_upperEval (burgersWitnessANN.chain.layerAt 0) x) 0
    rw [hlo_eval, hhi_eval]
    dsimp only [Ab₁]
    rw [actStep_lowerEval_apply, actStep_upperEval_apply, hAb₂L, hAb₂U, hAb₂b.1, hAb₂b.2,
      hsum1, hsum1]
    dsimp only
    have hw0 : burgersWitnessL2.weight 0 (i₀.cast burgersWitnessANN_dimAt_one) = 1 / 20 := by
      simp [burgersWitnessL2, i₀]
    have hw1 : burgersWitnessL2.weight 0 (i₁.cast burgersWitnessANN_dimAt_one) = -1 / 20 := by
      simp [burgersWitnessL2, i₁]
    rw [hw0, hw1, NumericalAnalysis.posPart_of_nonneg (by norm_num),
      NumericalAnalysis.negPart_of_nonneg (by norm_num),
      NumericalAnalysis.posPart_of_nonpos (by norm_num),
      NumericalAnalysis.negPart_of_nonpos (by norm_num)]
    refine ⟨by linarith [hr0.1.1, hr1.2.2], by linarith [hr0.1.2, hr1.2.1],
      by linarith [hr0.2.1, hr1.1.2], by linarith [hr0.2.2, hr1.1.1]⟩
  refine ⟨hpt, witness_concretize_bounds_of_pointwise _ B (crownTanhANN_sound burgersWitnessANN B)
    (fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.2.2⟩)⟩

lemma witness_ofReadout_stepBackward_eval {dOut dPrev dCur dX : ℕ}
    (W : Matrix (Fin dOut) (Fin dCur) ℝ) (s : HybridLayerStep dPrev dCur dX)
    (u : Fin dPrev → ℝ) (x : Fin dX → ℝ) (i : Fin dOut) :
    ((HybridLinearBound.ofReadout W).stepBackward s).lowerEval u x i =
        ∑ j : Fin dCur, (NumericalAnalysis.posPart (W i j) * s.lowerEval u x j +
          NumericalAnalysis.negPart (W i j) * s.upperEval u x j) ∧
      ((HybridLinearBound.ofReadout W).stepBackward s).upperEval u x i =
        ∑ j : Fin dCur, (NumericalAnalysis.posPart (W i j) * s.upperEval u x j +
          NumericalAnalysis.negPart (W i j) * s.lowerEval u x j) := by
  rw [HybridLinearBound.lowerEval_def, HybridLinearBound.upperEval_def,
    HybridLinearBound.stepBackward_def, HybridLinearBound.ofReadout_matU_L,
    HybridLinearBound.ofReadout_matU_U, HybridLinearBound.ofReadout_matX_L,
    HybridLinearBound.ofReadout_matX_U, HybridLinearBound.ofReadout_biasL,
    HybridLinearBound.ofReadout_biasU, zero_add, zero_add, zero_add, zero_add]
  have hlo : (matPos W * s.beta0 + matNeg W * s.alpha0) *ᵥ u +
      (matPos W * s.lowerMatX + matNeg W * s.upperMatX) *ᵥ x +
      (matPos W *ᵥ s.lowerBias + matNeg W *ᵥ s.upperBias) =
      matPos W *ᵥ s.lowerEval u x + matNeg W *ᵥ s.upperEval u x := by
    rw [s.lowerEval_eq, s.upperEval_eq]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel_nf
  have hhi : (matPos W * s.alpha0 + matNeg W * s.beta0) *ᵥ u +
      (matPos W * s.upperMatX + matNeg W * s.lowerMatX) *ᵥ x +
      (matPos W *ᵥ s.upperBias + matNeg W *ᵥ s.lowerBias) =
      matPos W *ᵥ s.upperEval u x + matNeg W *ᵥ s.lowerEval u x := by
    rw [s.lowerEval_eq, s.upperEval_eq]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel_nf
  rw [hlo, hhi]
  refine ⟨?_, ?_⟩ <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, matPos_apply, matNeg_apply,
      ← Finset.sum_add_distrib]

lemma witness_eval_exact_affine {dIn : ℕ} {mL mU x : Fin dIn → ℝ} {bL bU y s c : ℝ}
    (hm : mL = mU) (hb : bL = bU) (hy : mL ⬝ᵥ x + bL = y) :
    (NumericalAnalysis.posPart s • mL + NumericalAnalysis.negPart s • mU) ⬝ᵥ x +
      (NumericalAnalysis.posPart s * bL + NumericalAnalysis.negPart s * bU + c) =
      s * y + c := by
  subst hm hb
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc NumericalAnalysis.posPart s * (mL ⬝ᵥ x) + NumericalAnalysis.negPart s * (mL ⬝ᵥ x) +
          (NumericalAnalysis.posPart s * bL + NumericalAnalysis.negPart s * bL + c)
      = (NumericalAnalysis.posPart s + NumericalAnalysis.negPart s) * (mL ⬝ᵥ x + bL) + c := by
          ring
    _ = s * y + c := by rw [NumericalAnalysis.posPart_add_negPart s, hy]

private lemma firstDerivLayerStep_zero_eval (Φ : ANN) {σ σ' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (η ζ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) (j : Fin (Φ.dimAt 1)) :
    let i0 : Fin (Φ.dimAt 0) := i.cast Φ.dimAt_zero.symm
    let u0 : Fin (Φ.dimAt 0) → ℝ := Pi.single i0 1
    let step0 := firstDerivLayerStep Φ B P rel1 η ζ i 0
    step0.lowerEval u0 x j = (layerJacobianBound Φ P rel1 0 j).lowerEval x i0 ∧
      step0.upperEval u0 x j = (layerJacobianBound Φ P rel1 0 j).upperEval x i0 := by
  intro i0 u0 step0
  rw [HybridLayerStep.lowerEval_apply, HybridLayerStep.upperEval_apply,
    AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply]
  have hlo : ∀ n : Fin (Φ.dimAt 0),
      step0.beta0 j n * u0 n + step0.beta3 j n ⬝ᵥ x + step0.beta4 j n =
        if n = i0 then (layerJacobianBound Φ P rel1 0 j).matL i0 ⬝ᵥ x +
          (layerJacobianBound Φ P rel1 0 j).biasL i0 else 0 := fun n ↦ by
    dsimp only [step0]
    simp only [firstDerivLayerStep_def, firstDerivLayerStepAt_beta0, firstDerivLayerStepAt_beta3,
      firstDerivLayerStepAt_beta4, firstDerivBeta0_eq, firstDerivBeta1_eq, firstDerivBeta2_eq,
      firstDerivBeta3_def, firstDerivBeta4_def, firstDerivHiddenBox_zero_lo,
      firstDerivHiddenBox_zero_hi]
    by_cases hn : n = i0
    · subst hn
      have hu : u0 i0 = 1 := Pi.single_eq_same i0 1
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) i0 = 1 := Pi.single_eq_same i0 1
      rw [hu, hp]
      have h1 : ζ 0 j i0 * 1 + (1 - ζ 0 j i0) * 1 = 1 := by ring
      rw [h1, NumericalAnalysis.posPart_of_nonneg zero_le_one,
        NumericalAnalysis.negPart_of_nonneg zero_le_one, one_smul, zero_smul, add_zero, one_mul,
        zero_mul, add_zero]
      simp only [↓reduceIte]; ring
    · have hu : u0 n = 0 := Pi.single_eq_of_ne hn 1
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) n = 0 := Pi.single_eq_of_ne hn 1
      rw [hu, hp]
      have h0 : ζ 0 j n * 0 + (1 - ζ 0 j n) * 0 = 0 := by ring
      rw [h0, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [zero_smul, add_zero, zero_dotProduct, zero_mul, mul_zero, hn, ↓reduceIte]; ring
  have hhi : ∀ n : Fin (Φ.dimAt 0),
      step0.alpha0 j n * u0 n + step0.alpha3 j n ⬝ᵥ x + step0.alpha4 j n =
        if n = i0 then (layerJacobianBound Φ P rel1 0 j).matU i0 ⬝ᵥ x +
          (layerJacobianBound Φ P rel1 0 j).biasU i0 else 0 := fun n ↦ by
    dsimp only [step0]
    simp only [firstDerivLayerStep_def, firstDerivLayerStepAt_alpha0, firstDerivLayerStepAt_alpha3,
      firstDerivLayerStepAt_alpha4, firstDerivAlpha0_eq, firstDerivAlpha1_eq, firstDerivAlpha2_eq,
      firstDerivAlpha3_def, firstDerivAlpha4_def, firstDerivHiddenBox_zero_lo,
      firstDerivHiddenBox_zero_hi]
    by_cases hn : n = i0
    · subst hn
      have hu : u0 i0 = 1 := Pi.single_eq_same i0 1
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) i0 = 1 := Pi.single_eq_same i0 1
      rw [hu, hp]
      have h1 : η 0 j i0 * 1 + (1 - η 0 j i0) * 1 = 1 := by ring
      rw [h1, NumericalAnalysis.posPart_of_nonneg zero_le_one,
        NumericalAnalysis.negPart_of_nonneg zero_le_one, one_smul, zero_smul, add_zero, one_mul,
        zero_mul, add_zero]
      simp only [↓reduceIte]; ring
    · have hu : u0 n = 0 := Pi.single_eq_of_ne hn 1
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) n = 0 := Pi.single_eq_of_ne hn 1
      rw [hu, hp]
      have h0 : η 0 j n * 0 + (1 - η 0 j n) * 0 = 0 := by ring
      rw [h0, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [zero_smul, add_zero, zero_dotProduct, zero_mul, mul_zero, hn, ↓reduceIte]; ring
  simp only [hlo, hhi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, and_self]

private lemma tanhDerivRelaxation_witness_abs_le {l u y : ℝ}
    (hreg : l ≥ tanhDerivInflectPos ∨ u ≤ tanhDerivInflectNeg) (hlu : l ≤ u)
    (hw : u - l ≤ 1) (hy : y ∈ Set.Icc l u) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    |(tanhDerivRelaxation α hα0 hα1 l u hlu).lower.eval y| ≤ 2 ∧
      |(tanhDerivRelaxation α hα0 hα1 l u hlu).upper.eval y| ≤ 2 := by
  have hchar : (tanhDerivRelaxation α hα0 hα1 l u hlu).lower =
        tangentLine tanhDeriv tanhSecondDeriv ((l + u) / 2) ∧
      (tanhDerivRelaxation α hα0 hα1 l u hlu).upper = secantLine tanhDeriv l u := by
    rcases hreg with hl | hu
    · exact tanhDerivRelaxation_of_pos_le α hα0 hα1 hlu hl
    · exact tanhDerivRelaxation_of_le_neg α hα0 hα1 hlu hu
  set d := (l + u) / 2
  have hd_val : |tanhDeriv d| ≤ 1 := by
    rw [tanhDeriv_def]
    exact abs_le.mpr ⟨by linarith [tanhDeriv_pos d, tanhDeriv_def d],
      by linarith [sq_nonneg (Real.tanh d)]⟩
  have hsec := witness_secantLine_mem_Icc (f := tanhDeriv) (a := 0) (b := 1)
    (fun z _ ↦ ⟨(tanhDeriv_pos z).le, tanhDeriv_le_one z⟩) hy
  have hd2_abs : |tanhSecondDeriv d| ≤ 2 := by
    rw [tanhSecondDeriv_def]
    have ht : |Real.tanh d| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh d).le, (Real.tanh_lt_one d).le⟩
    have hs : 0 ≤ 1 - Real.tanh d ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hs1 : 1 - Real.tanh d ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh d)]
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hs]
    nlinarith [abs_nonneg (Real.tanh d)]
  have hyd : |y - d| ≤ 1 / 2 := abs_le.mpr
    ⟨by dsimp [d]; linarith [hy.1], by dsimp [d]; linarith [hy.2]⟩
  have htan := witness_tangentLine_abs_le (f := tanhDeriv) (f' := tanhSecondDeriv)
    hd_val hd2_abs hyd (by norm_num)
  rw [hchar.1, hchar.2]
  exact ⟨le_trans htan (by norm_num), abs_le.mpr ⟨by linarith [hsec.1], by linarith [hsec.2]⟩⟩

lemma witness_tanhFirstDerivBound_bounds {B : IntervalBox 2}
    (hsub : ∀ y, B.mem y → burgersSpaceTimeBox.mem y)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (η₁ ζ₁ : ∀ k : ℕ, Fin (burgersWitnessANN.dimAt (k + 1)) →
      Fin (burgersWitnessANN.dimAt k) → ℝ)
    (hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 2) :
    (∀ x : Fin 2 → ℝ, B.mem x →
      |(tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).lowerEval x 0| ≤ 1 / 20 ∧
      |(tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).upperEval x 0| ≤ 1 / 20) ∧
    (-(1 / 20 : ℝ) ≤
        ((tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).concretize B).lo 0 ∧
      ((tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).concretize B).hi 0 ≤
        1 / 20) := by
  have hbox0 := witness_preAct_zero_box_bounds hsub
  set P := PreActivationBounds.ofCrownTanh burgersWitnessANN B
  set rel1 := tanhDerivRel burgersWitnessANN P α hα0 hα1
  let i₀ : Fin (burgersWitnessANN.dimAt 1) := ⟨0, by decide⟩
  let i₁ : Fin (burgersWitnessANN.dimAt 1) := ⟨1, by decide⟩
  have hsum1 : ∀ f : Fin (burgersWitnessANN.dimAt 1) → ℝ,
      (∑ j, f j) = f i₀ + f i₁ := fun f ↦ by
    have h := Equiv.sum_comp (finCongr burgersWitnessANN_dimAt_one.symm) f
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hInfPos : tanhDerivInflectPos < 11 / 4 :=
    lt_trans tanhDerivInflectPos_lt_one_cert (by norm_num)
  have hInfNeg : -11 / 4 < tanhDerivInflectNeg := by
    rw [tanhDerivInflectNeg_def]; linarith
  have hjac_pt : ∀ (x : Fin 2 → ℝ) (hx : B.mem x) (j : Fin (burgersWitnessANN.dimAt 1)),
      |(layerJacobianBound burgersWitnessANN P rel1 0 j).lowerEval x
          (i.cast burgersWitnessANN_dimAt_zero.symm)| ≤ 1 / 2 ∧
      |(layerJacobianBound burgersWitnessANN P rel1 0 j).upperEval x
          (i.cast burgersWitnessANN_dimAt_zero.symm)| ≤ 1 / 2 := by
    intro x hx j
    let n := i.cast burgersWitnessANN_dimAt_zero.symm
    have hpre_eq := witness_preAct_zero_linBounds B x j
    dsimp only at hpre_eq
    rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hpre_eq
    set y := burgersWitnessL1.eval x (j.cast burgersWitnessANN_dimAt_one)
    have hy_mem : y ∈ Set.Icc ((P.boxBounds 0).lo j) ((P.boxBounds 0).hi j) := by
      have hbox := P.box_sound 0 x hx j
      rw [ANN.preAct_zero] at hbox
      exact hbox
    have hrel_abs : |(rel1 0 j).lower.eval y| ≤ 2 ∧ |(rel1 0 j).upper.eval y| ≤ 2 := by
      rcases burgersWitness_fin_dim1_cases j with rfl | rfl
      · simpa only [rel1, tanhDerivRel_apply] using
          tanhDerivRelaxation_witness_abs_le (Or.inl (le_trans hInfPos.le hbox0.1.1))
            ((P.boxBounds 0).le i₀) (by linarith [hbox0.1.1, hbox0.1.2]) hy_mem α hα0 hα1
      · simpa only [rel1, tanhDerivRel_apply] using
          tanhDerivRelaxation_witness_abs_le (Or.inr (le_trans hbox0.2.2 hInfNeg.le))
            ((P.boxBounds 0).le i₁) (by linarith [hbox0.2.1, hbox0.2.2]) hy_mem α hα0 hα1
    have hmat_eq : (P.linBounds 0).matL j = (P.linBounds 0).matU j ∧
        (P.linBounds 0).biasL j = (P.linBounds 0).biasU j := by
      have hP : P.linBounds 0 = (AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep
          (burgersWitnessChain.layerAt 0) := by
        rw [PreActivationBounds.ofCrownTanh_linBounds, crownPreActBound_def, crownBackprop_zero]
      rw [hP]
      exact ⟨by simp, by simp⟩
    have hL_eval : (layerJacobianBound burgersWitnessANN P rel1 0 j).lowerEval x n =
        NumericalAnalysis.posPart ((burgersWitnessANN.layerAt 0).weight j n) *
          (rel1 0 j).lower.eval y +
        NumericalAnalysis.negPart ((burgersWitnessANN.layerAt 0).weight j n) *
          (rel1 0 j).upper.eval y := by
      simp only [AffineVecBound.lowerEval_apply, layerJacobianBound_matL, layerJacobianBound_biasL,
        jacLambda2_def, jacLambda3_def,
        witness_eval_exact_affine hmat_eq.1 hmat_eq.2 hpre_eq.1, jacLambda0_def, jacLambda1_def,
        AffineFun.eval_def]
      ring
    have hU_eval : (layerJacobianBound burgersWitnessANN P rel1 0 j).upperEval x n =
        NumericalAnalysis.posPart ((burgersWitnessANN.layerAt 0).weight j n) *
          (rel1 0 j).upper.eval y +
        NumericalAnalysis.negPart ((burgersWitnessANN.layerAt 0).weight j n) *
          (rel1 0 j).lower.eval y := by
      simp only [AffineVecBound.upperEval_apply, layerJacobianBound_matU, layerJacobianBound_biasU,
        jacIota2_def, jacIota3_def,
        witness_eval_exact_affine hmat_eq.1.symm hmat_eq.2.symm hpre_eq.2, jacIota0_def,
        jacIota1_def, AffineFun.eval_def]
      ring
    have hw_abs : |(burgersWitnessANN.layerAt 0).weight j n| ≤ 1 / 4 :=
      burgersWitnessL1_weight_abs (j.cast burgersWitnessANN_dimAt_one) i
    rw [hL_eval, hU_eval]
    exact ⟨le_trans
        (witness_abs_posPart_mul_add_negPart_mul_le hw_abs hrel_abs.1 hrel_abs.2 (by norm_num))
        (by norm_num),
      le_trans
        (witness_abs_posPart_mul_add_negPart_mul_le hw_abs hrel_abs.2 hrel_abs.1 (by norm_num))
        (by norm_num)⟩
  have hw2_0 : outputWeightMatrix burgersWitnessANN 0 i₀ = 1 / 20 :=
    burgersWitness_outputWeight.1
  have hw2_1 : outputWeightMatrix burgersWitnessANN 0 i₁ = -1 / 20 :=
    burgersWitness_outputWeight.2
  have hpt : ∀ x : Fin 2 → ℝ, B.mem x →
      |(tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).lowerEval x 0| ≤ 1 / 20 ∧
      |(tanhFirstDerivBound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ i).upperEval x 0| ≤ 1 / 20 := by
    intro x hx
    let W : Matrix (Fin 1) (Fin (burgersWitnessANN.dimAt 1)) ℝ :=
      outputWeightMatrix burgersWitnessANN
    have hstep : hybridBackprop burgersWitnessANN.dimAt
          (firstDerivLayerStep burgersWitnessANN B P rel1 η₁ ζ₁ i)
          (burgersWitnessANN.length - 1)
          (HybridLinearBound.ofReadout (outputWeightMatrix burgersWitnessANN)) =
        (HybridLinearBound.ofReadout W).stepBackward
          (firstDerivLayerStep burgersWitnessANN B P rel1 η₁ ζ₁ i 0) :=
      (hybridBackprop_succ _ _ 0 _).trans (hybridBackprop_zero _ _ _)
    rw [tanhFirstDerivBound_def, firstDerivBound_def, HybridLinearBound.toAffineVecBound_lowerEval,
      HybridLinearBound.toAffineVecBound_upperEval, firstDerivHybridBound_def,
      hybridBackpropReadout_def]
    dsimp only
    rw [hstep]
    have hrb := witness_ofReadout_stepBackward_eval W
      (firstDerivLayerStep burgersWitnessANN B P rel1 η₁ ζ₁ i 0)
      (Pi.single (i.cast burgersWitnessANN.dimAt_zero.symm) 1) x 0
    rw [hrb.1, hrb.2, hsum1, hsum1]
    have hs0 := firstDerivLayerStep_zero_eval burgersWitnessANN B P rel1 η₁ ζ₁ i x i₀
    have hs1 := firstDerivLayerStep_zero_eval burgersWitnessANN B P rel1 η₁ ζ₁ i x i₁
    dsimp only at hs0 hs1
    rw [hs0.1, hs0.2, hs1.1, hs1.2]
    have h0 := hjac_pt x hx i₀
    have h1 := hjac_pt x hx i₁
    have hW0 : W 0 i₀ = 1 / 20 := hw2_0
    have hW1 : W 0 i₁ = -1 / 20 := hw2_1
    rw [hW0, hW1, NumericalAnalysis.posPart_of_nonneg (by norm_num),
      NumericalAnalysis.negPart_of_nonneg (by norm_num),
      NumericalAnalysis.posPart_of_nonpos (by norm_num),
      NumericalAnalysis.negPart_of_nonpos (by norm_num)]
    refine ⟨?_, ?_⟩ <;>
    · refine le_trans (abs_add_le _ _) ?_
      rw [zero_mul, add_zero, zero_mul, zero_add, abs_mul, abs_mul,
        show |(1 / 20 : ℝ)| = 1 / 20 by norm_num,
        show |(-1 / 20 : ℝ)| = 1 / 20 by norm_num]
      nlinarith [h0.1, h0.2, h1.1, h1.2]
  refine ⟨hpt, witness_concretize_bounds_of_pointwise _ B
    (tanhFirstDerivBound_sound burgersWitnessANN B α hα0 hα1 η₁ ζ₁ hη₁ hζ₁ i)
    (fun y hy ↦ ⟨(abs_le.mp (hpt y hy).1).1, (abs_le.mp (hpt y hy).2).2⟩)⟩

end

end Papers.arxiv_2305_10157
