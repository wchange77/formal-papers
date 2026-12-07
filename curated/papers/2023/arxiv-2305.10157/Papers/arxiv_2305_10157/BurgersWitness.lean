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

public import Papers.arxiv_2305_10157.BurgersWitnessSecondDeriv

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Concrete Burgers PINN Certification Witness (`arXiv:2305.10157v1`)

Instantiates the end-to-end certification theorem `burgers_isGloballyCorrectPINN_of_partialCrown`
and **Definition 1** (`IsGloballyCorrectPINN burgersProblem`) under standard Lean axioms on the
non-degenerate `2 → 2 → 1` `Real.tanh` network `burgersWitnessANN` over `[0, 1] × [-1, 1]` with
`N₀ = 1` input split via `splitAllBoxes`, establishing positive certified tolerances
`0 < δ₀ ≤ 2`, `0 < δ_b ≤ 1`, `0 < ε ≤ 1`, the `NeuralNetwork.physicsLoss` bound, and
`pdeResidual burgersProblem.N_op u ![0, 0] ≠ 0` (`exists_burgers_partialCrown_certified_pinn`).
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

private lemma witness_initRelaxation_bounds {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (hcase : (l = -1 ∧ u = 0) ∨ (l = 0 ∧ u = 1)) (y : ℝ) :
    -1 ≤ (burgersInitRelaxation l u hl hlu hu).lower.eval y ∧
      (burgersInitRelaxation l u hl hlu hu).upper.eval y ≤ 1 := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hch := burgersInitRelaxation_of_nonpos hl hlu (le_rfl : (0 : ℝ) ≤ 0) hu
    rw [hch.1, hch.2]
    have hlo : (secantLine burgersInitFun (-1) 0).eval y = 0 := by
      rw [secantLine_eval_eq_combo burgersInitFun (by norm_num : (0 : ℝ) ≠ -1) y,
        burgersInitFun_neg_one, burgersInitFun_zero]
      ring
    have hhi : (tangentLine burgersInitFun burgersInitDeriv ((-1 + 0) / 2)).eval y = 1 := by
      rw [show ((-1 + 0 : ℝ) / 2) = -1 / 2 by norm_num, tangentLine_eval,
        burgersInitFun_neg_half, burgersInitDeriv_def,
        show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      ring
    rw [hlo, hhi]
    exact ⟨by norm_num, by norm_num⟩
  · have hch := burgersInitRelaxation_of_pos hl (le_rfl : (0 : ℝ) ≤ 0) hlu
      (by norm_num : (0 : ℝ) < 1) hu
    rw [hch.1, hch.2]
    have hlo : (tangentLine burgersInitFun burgersInitDeriv ((0 + 1) / 2)).eval y = -1 := by
      rw [show ((0 + 1 : ℝ) / 2) = 1 / 2 by norm_num, tangentLine_eval,
        burgersInitFun_half, burgersInitDeriv_def,
        show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      ring
    have hhi : (secantLine burgersInitFun 0 1).eval y = 0 := by
      rw [secantLine_eval_eq_combo burgersInitFun (by norm_num : (1 : ℝ) ≠ 0) y,
        burgersInitFun_zero, burgersInitFun_one]
      ring
    rw [hlo, hhi]
    exact ⟨by norm_num, by norm_num⟩

private lemma witness_burgersInitBounder_bounds {B' : IntervalBox 1}
    (hB' : B' ∈ splitAllBoxes burgersSpatialBox) :
    -1 ≤ (burgersInitBounder burgersWitnessChain B').1 ∧
      (burgersInitBounder burgersWitnessChain B').2 ≤ 6 / 5 := by
  obtain ⟨s, rfl⟩ := (mem_splitAllBoxes_iff burgersSpatialBox B').mp hB'
  have hcase : ((burgersSpatialBox.splitAll s).lo 0 = -1 ∧
        (burgersSpatialBox.splitAll s).hi 0 = 0) ∨
      ((burgersSpatialBox.splitAll s).lo 0 = 0 ∧
        (burgersSpatialBox.splitAll s).hi 0 = 1) := by
    have hlo0 : burgersSpatialBox.lo 0 = -1 := rfl
    have hhi0 : burgersSpatialBox.hi 0 = 1 := rfl
    have hmid0 : burgersSpatialBox.mid 0 = 0 := by
      rw [IntervalBox.mid_apply, hlo0, hhi0]; norm_num
    rw [IntervalBox.splitAll_lo, IntervalBox.splitAll_hi, hlo0, hhi0, hmid0]
    cases s 0
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hl : -1 ≤ (burgersSpatialBox.splitAll s).lo 0 := by
    rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hu : (burgersSpatialBox.splitAll s).hi 0 ≤ 1 := by
    rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hsub_slice : ∀ y, (boxSliceTimeZero (burgersSpatialBox.splitAll s)).mem y →
      burgersSpaceTimeBox.mem y := by
    intro y hy
    change (spaceTimeBox 1 zero_le_one burgersSpatialBox).mem y
    rw [mem_spaceTimeBox_iff, mem_spaceTimeDomain_iff]
    refine ⟨?_, fun k ↦ ?_⟩
    · have h0 := hy 0
      rw [boxSliceTimeZero_lo, boxSliceTimeZero_hi, Fin.cons_zero, Fin.cons_zero] at h0
      exact ⟨h0.1, le_trans h0.2 zero_le_one⟩
    · rw [Fin.eq_zero k]
      have hk := hy (Fin.succ 0)
      rw [boxSliceTimeZero_lo, boxSliceTimeZero_hi, Fin.cons_succ, Fin.cons_succ] at hk
      have hsp := (isValidDomainSplit_splitAllBoxes 1 burgersSpatialBox).2.2 _ hB'
        (Fin.tail y) (fun j ↦ by rw [Fin.eq_zero j]; exact hk)
      exact hsp 0
  have hcr := (crownTanh_witness_bounds hsub_slice).1
  rw [burgersInitBounder_def, dite_eq_left ⟨hl, hu⟩]
  set Ab := crownTanhANN burgersWitnessANN (boxSliceTimeZero (burgersSpatialBox.splitAll s))
  set R := burgersInitRelaxation ((burgersSpatialBox.splitAll s).lo 0)
    ((burgersSpatialBox.splitAll s).hi 0) hl ((burgersSpatialBox.splitAll s).le 0) hu
  have hpt : ∀ z : ℝ,
      z = (burgersSpatialBox.splitAll s).lo 0 ∨ z = (burgersSpatialBox.splitAll s).hi 0 →
      -1 ≤ (initialDiffLower (sliceTimeZeroLower Ab) R).eval z ∧
        (initialDiffUpper (sliceTimeZeroUpper Ab) R).eval z ≤ 6 / 5 := by
    intro z hz
    have hz_mem : (burgersSpatialBox.splitAll s).mem (fun _ ↦ z) := fun i ↦ by
      rw [Fin.eq_zero i]
      rcases hz with rfl | rfl
      · exact ⟨le_rfl, (burgersSpatialBox.splitAll s).le 0⟩
      · exact ⟨(burgersSpatialBox.splitAll s).le 0, le_rfl⟩
    have hslice_mem : (boxSliceTimeZero (burgersSpatialBox.splitAll s)).mem
        (spaceTimeVec 0 (fun _ ↦ z)) :=
      (mem_boxSliceTimeZero_iff (burgersSpatialBox.splitAll s) (fun _ ↦ z)).mpr hz_mem
    have hAb := hcr (spaceTimeVec 0 (fun _ ↦ z)) hslice_mem
    have hR := witness_initRelaxation_bounds hl ((burgersSpatialBox.splitAll s).le 0) hu hcase z
    rw [initialDiffLower_eval, initialDiffUpper_eval, sliceTimeZeroLower_eval,
      sliceTimeZeroUpper_eval]
    exact ⟨by linarith [hAb.1, hR.2], by linarith [hAb.2.2.2, hR.1]⟩
  have hlo_pt := hpt _ (Or.inl rfl)
  have hhi_pt := hpt _ (Or.inr rfl)
  change -1 ≤ (affineIntervalOn (initialDiffLower (sliceTimeZeroLower Ab) R)
      ((burgersSpatialBox.splitAll s).lo 0) ((burgersSpatialBox.splitAll s).hi 0)).lo ∧
    (affineIntervalOn (initialDiffUpper (sliceTimeZeroUpper Ab) R)
      ((burgersSpatialBox.splitAll s).lo 0) ((burgersSpatialBox.splitAll s).hi 0)).hi ≤ 6 / 5
  rw [affineIntervalOn_lo, affineIntervalOn_hi]
  exact ⟨le_min hlo_pt.1 hhi_pt.1, max_le hlo_pt.2 hhi_pt.2⟩

private lemma witness_residualBounder_bounds :
    let res := burgersResidualBounder burgersWitnessChain
      0 le_rfl zero_le_one 0 le_rfl zero_le_one 0 le_rfl zero_le_one
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0
      burgersSpaceTimeBox;
    -(1 / 2 : ℝ) ≤ res.1 ∧ res.2 ≤ 1 / 2 := by
  have hsub : ∀ y, burgersSpaceTimeBox.mem y → burgersSpaceTimeBox.mem y := fun _ hy ↦ hy
  have h00 : ∀ k (j : Fin (burgersWitnessANN.dimAt (k + 1))) (n : Fin (burgersWitnessANN.dimAt k)),
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hu := crownTanh_witness_bounds hsub
  have hut := witness_tanhFirstDerivBound_bounds hsub 0 le_rfl zero_le_one
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) h00 h00 0
  have hux := witness_tanhFirstDerivBound_bounds hsub 0 le_rfl zero_le_one
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) h00 h00 1
  have huxx := witness_tanhSecondDerivBound_bounds hsub 0 le_rfl zero_le_one
    0 le_rfl zero_le_one 0 le_rfl zero_le_one (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1
  rw [burgersResidualBounder_def]
  set Ab_u := crownTanhANN burgersWitnessANN burgersSpaceTimeBox
  set box_u := Ab_u.concretize burgersSpaceTimeBox
  set Ab_ut := tanhFirstDerivBound burgersWitnessANN burgersSpaceTimeBox 0 le_rfl zero_le_one
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) 0
  set Ab_ux := tanhFirstDerivBound burgersWitnessANN burgersSpaceTimeBox 0 le_rfl zero_le_one
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) 1
  set box_ux := Ab_ux.concretize burgersSpaceTimeBox
  set Ab_uxx := tanhSecondDerivBound burgersWitnessANN burgersSpaceTimeBox 0 le_rfl zero_le_one
    0 le_rfl zero_le_one 0 le_rfl zero_le_one (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1
  set gBounds : Fin 4 → AffineVecBound 1 2 := ![Ab_u, Ab_ut, Ab_ux, Ab_uxx]
  set E := burgersResidualEnvelope burgersViscosity (box_u.lo 0) (box_u.hi 0)
    (box_ux.lo 0) (box_ux.hi 0) 0 0
  change -(1 / 2 : ℝ) ≤ (substResidualBoxBounds E gBounds burgersSpaceTimeBox).1 ∧
    (substResidualBoxBounds E gBounds burgersSpaceTimeBox).2 ≤ 1 / 2
  rw [substResidualBoxBounds_eq_witness E gBounds burgersSpaceTimeBox]
  dsimp only
  set Ab := substResidualAffineBound E gBounds
  set xmin := burgersSpaceTimeBox.minWitness (Ab.matL 0)
  set xmax := burgersSpaceTimeBox.maxWitness (Ab.matU 0)
  have hxmin_mem : burgersSpaceTimeBox.mem xmin := burgersSpaceTimeBox.minWitness_mem _
  have hxmax_mem : burgersSpaceTimeBox.mem xmax := burgersSpaceTimeBox.maxWitness_mem _
  have hnu_pos : 0 ≤ burgersViscosity := by
    rw [burgersViscosity_def]; exact div_nonneg (by norm_num) Real.pi_pos.le
  have hnu_le : burgersViscosity ≤ 1 := by
    rw [burgersViscosity_def, div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have huL_abs : |box_u.lo 0| ≤ 1 / 5 := by
    have h1 := hu.2.1
    have h2 : box_u.lo 0 ≤ box_u.hi 0 := box_u.le 0
    exact abs_le.mpr ⟨by linarith, by linarith [hu.2.2]⟩
  have huU_abs : |box_u.hi 0| ≤ 1 / 5 := by
    have h1 := hu.2.1
    have h2 : box_u.lo 0 ≤ box_u.hi 0 := box_u.le 0
    exact abs_le.mpr ⟨by linarith, hu.2.2⟩
  have huxL_abs : |box_ux.lo 0| ≤ 1 / 20 := by
    have h1 := hux.2.1
    have h2 : box_ux.lo 0 ≤ box_ux.hi 0 := box_ux.le 0
    exact abs_le.mpr ⟨h1, by linarith [hux.2.2]⟩
  have huxU_abs : |box_ux.hi 0| ≤ 1 / 20 := by
    have h1 := hux.2.1
    have h2 : box_ux.lo 0 ≤ box_ux.hi 0 := box_ux.le 0
    exact abs_le.mpr ⟨by linarith, hux.2.2⟩
  have hconstL : |E.constL| ≤ 1 / 100 := by
    change |mcLowerC (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 100
    rw [mcLowerC_def]
    simp only [sub_zero, one_mul, zero_mul, add_zero, abs_neg, abs_mul]
    exact le_trans (mul_le_mul huL_abs huxL_abs (abs_nonneg _) (by norm_num)) (by norm_num)
  have hconstU : |E.constU| ≤ 1 / 100 := by
    change |mcUpperC (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 100
    rw [mcUpperC_def]
    simp only [sub_zero, one_mul, zero_mul, add_zero, abs_neg, abs_mul]
    exact le_trans (mul_le_mul huL_abs huxU_abs (abs_nonneg _) (by norm_num)) (by norm_num)
  have hg_abs : ∀ x : Fin 2 → ℝ, burgersSpaceTimeBox.mem x →
      |(gBounds 0).lowerEval x 0| ≤ 1 / 5 ∧ |(gBounds 0).upperEval x 0| ≤ 1 / 5 ∧
      |(gBounds 1).lowerEval x 0| ≤ 1 / 20 ∧ |(gBounds 1).upperEval x 0| ≤ 1 / 20 ∧
      |(gBounds 2).lowerEval x 0| ≤ 1 / 20 ∧ |(gBounds 2).upperEval x 0| ≤ 1 / 20 ∧
      |(gBounds 3).lowerEval x 0| ≤ 1 / 40 ∧ |(gBounds 3).upperEval x 0| ≤ 1 / 40 := by
    intro x hx
    have ha0 := hu.1 x hx
    have ha1 := hut.1 x hx
    have ha2 := hux.1 x hx
    have ha3 := huxx x hx
    change |Ab_u.lowerEval x 0| ≤ 1 / 5 ∧ |Ab_u.upperEval x 0| ≤ 1 / 5 ∧
      |Ab_ut.lowerEval x 0| ≤ 1 / 20 ∧ |Ab_ut.upperEval x 0| ≤ 1 / 20 ∧
      |Ab_ux.lowerEval x 0| ≤ 1 / 20 ∧ |Ab_ux.upperEval x 0| ≤ 1 / 20 ∧
      |Ab_uxx.lowerEval x 0| ≤ 1 / 40 ∧ |Ab_uxx.upperEval x 0| ≤ 1 / 40
    exact ⟨abs_le.mpr ⟨by linarith [ha0.1], ha0.2.1⟩,
      abs_le.mpr ⟨by linarith [ha0.2.2.1], ha0.2.2.2⟩,
      ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2⟩
  have hcL0 : |E.coeffL 0| ≤ 1 / 20 := by
    change |mcLowerA (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 20
    rw [mcLowerA_def]
    simpa using huxL_abs
  have hcL1 : |E.coeffL 1| ≤ 1 := by
    change |(1 : ℝ)| ≤ 1; norm_num
  have hcL2 : |E.coeffL 2| ≤ 1 / 5 := by
    change |mcLowerB (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 5
    rw [mcLowerB_def]
    simpa using huL_abs
  have hcL3 : |E.coeffL 3| ≤ 1 := by
    change |-burgersViscosity| ≤ 1
    rw [abs_neg, abs_of_nonneg hnu_pos]
    exact hnu_le
  have hcU0 : |E.coeffU 0| ≤ 1 / 20 := by
    change |mcUpperA (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 20
    rw [mcUpperA_def]
    simpa using huxU_abs
  have hcU1 : |E.coeffU 1| ≤ 1 := by
    change |(1 : ℝ)| ≤ 1; norm_num
  have hcU2 : |E.coeffU 2| ≤ 1 / 5 := by
    change |mcUpperB (box_u.lo 0) (box_u.hi 0) (box_ux.lo 0) (box_ux.hi 0) 0| ≤ 1 / 5
    rw [mcUpperB_def]
    simpa using huL_abs
  have hcU3 : |E.coeffU 3| ≤ 1 := by
    change |-burgersViscosity| ≤ 1
    rw [abs_neg, abs_of_nonneg hnu_pos]
    exact hnu_le
  have h3 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hlo_abs : |Ab.lowerEval xmin 0| ≤ 1 / 2 := by
    dsimp only [Ab]
    rw [substResidualAffineBound_lowerEval, Fin.sum_univ_four]
    have hx := hg_abs xmin hxmin_mem
    have t0 := witness_abs_posPart_mul_add_negPart_mul_le hcL0 hx.1 hx.2.1 (by norm_num)
    have t1 := witness_abs_posPart_mul_add_negPart_mul_le hcL1 hx.2.2.1 hx.2.2.2.1 (by norm_num)
    have t2 := witness_abs_posPart_mul_add_negPart_mul_le hcL2 hx.2.2.2.2.1 hx.2.2.2.2.2.1
      (by norm_num)
    have t3 := witness_abs_posPart_mul_add_negPart_mul_le hcL3 hx.2.2.2.2.2.2.1
      hx.2.2.2.2.2.2.2 (by norm_num)
    have hsum := abs_add_le
      (∑ m : Fin 4, (NumericalAnalysis.posPart (E.coeffL m) * (gBounds m).lowerEval xmin 0 +
        NumericalAnalysis.negPart (E.coeffL m) * (gBounds m).upperEval xmin 0)) E.constL
    rw [Fin.sum_univ_four] at hsum
    have hsum4 := h3
      (NumericalAnalysis.posPart (E.coeffL 0) * (gBounds 0).lowerEval xmin 0 +
        NumericalAnalysis.negPart (E.coeffL 0) * (gBounds 0).upperEval xmin 0)
      (NumericalAnalysis.posPart (E.coeffL 1) * (gBounds 1).lowerEval xmin 0 +
        NumericalAnalysis.negPart (E.coeffL 1) * (gBounds 1).upperEval xmin 0)
      (NumericalAnalysis.posPart (E.coeffL 2) * (gBounds 2).lowerEval xmin 0 +
        NumericalAnalysis.negPart (E.coeffL 2) * (gBounds 2).upperEval xmin 0)
      (NumericalAnalysis.posPart (E.coeffL 3) * (gBounds 3).lowerEval xmin 0 +
        NumericalAnalysis.negPart (E.coeffL 3) * (gBounds 3).upperEval xmin 0)
    linarith
  have hhi_abs : |Ab.upperEval xmax 0| ≤ 1 / 2 := by
    dsimp only [Ab]
    rw [substResidualAffineBound_upperEval, Fin.sum_univ_four]
    have hx := hg_abs xmax hxmax_mem
    have t0 := witness_abs_posPart_mul_add_negPart_mul_le hcU0 hx.2.1 hx.1 (by norm_num)
    have t1 := witness_abs_posPart_mul_add_negPart_mul_le hcU1 hx.2.2.2.1 hx.2.2.1 (by norm_num)
    have t2 := witness_abs_posPart_mul_add_negPart_mul_le hcU2 hx.2.2.2.2.2.1 hx.2.2.2.2.1
      (by norm_num)
    have t3 := witness_abs_posPart_mul_add_negPart_mul_le hcU3 hx.2.2.2.2.2.2.2
      hx.2.2.2.2.2.2.1 (by norm_num)
    have hsum := abs_add_le
      (∑ m : Fin 4, (NumericalAnalysis.posPart (E.coeffU m) * (gBounds m).upperEval xmax 0 +
        NumericalAnalysis.negPart (E.coeffU m) * (gBounds m).lowerEval xmax 0)) E.constU
    rw [Fin.sum_univ_four] at hsum
    have hsum4 := h3
      (NumericalAnalysis.posPart (E.coeffU 0) * (gBounds 0).upperEval xmax 0 +
        NumericalAnalysis.negPart (E.coeffU 0) * (gBounds 0).lowerEval xmax 0)
      (NumericalAnalysis.posPart (E.coeffU 1) * (gBounds 1).upperEval xmax 0 +
        NumericalAnalysis.negPart (E.coeffU 1) * (gBounds 1).lowerEval xmax 0)
      (NumericalAnalysis.posPart (E.coeffU 2) * (gBounds 2).upperEval xmax 0 +
        NumericalAnalysis.negPart (E.coeffU 2) * (gBounds 2).lowerEval xmax 0)
      (NumericalAnalysis.posPart (E.coeffU 3) * (gBounds 3).upperEval xmax 0 +
        NumericalAnalysis.negPart (E.coeffU 3) * (gBounds 3).lowerEval xmax 0)
    linarith
  exact ⟨(abs_le.mp hlo_abs).1, (abs_le.mp hhi_abs).2⟩

private lemma witness_leftBd_sub (y : Fin 2 → ℝ) (hy : burgersLeftBdBox.mem y) :
    burgersSpaceTimeBox.mem y := by
  change (spaceTimeBox 1 zero_le_one burgersSpatialBox).mem y
  rw [mem_spaceTimeBox_iff, mem_spaceTimeDomain_iff]
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := by
    have h0 := hy 0
    rw [burgersLeftBdBox_lo, burgersLeftBdBox_hi, Matrix.cons_val_zero,
      Matrix.cons_val_zero] at h0
    exact h0
  have hy1 : y 1 = -1 := by
    have h1 := hy 1
    rw [burgersLeftBdBox_lo, burgersLeftBdBox_hi] at h1
    change (-1 : ℝ) ≤ y 1 ∧ y 1 ≤ -1 at h1
    linarith
  refine ⟨hy0, fun k ↦ ?_⟩
  rw [Fin.eq_zero k]
  have hsp_lo : burgersSpatialBox.lo 0 = -1 := rfl
  have hsp_hi : burgersSpatialBox.hi 0 = 1 := rfl
  change burgersSpatialBox.lo 0 ≤ y 1 ∧ y 1 ≤ burgersSpatialBox.hi 0
  rw [hsp_lo, hsp_hi, hy1]
  exact ⟨le_rfl, by norm_num⟩

private lemma witness_rightBd_sub (y : Fin 2 → ℝ) (hy : burgersRightBdBox.mem y) :
    burgersSpaceTimeBox.mem y := by
  change (spaceTimeBox 1 zero_le_one burgersSpatialBox).mem y
  rw [mem_spaceTimeBox_iff, mem_spaceTimeDomain_iff]
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := by
    have h0 := hy 0
    rw [burgersRightBdBox_lo, burgersRightBdBox_hi, Matrix.cons_val_zero,
      Matrix.cons_val_zero] at h0
    exact h0
  have hy1 : y 1 = 1 := by
    have h1 := hy 1
    rw [burgersRightBdBox_lo, burgersRightBdBox_hi] at h1
    change (1 : ℝ) ≤ y 1 ∧ y 1 ≤ 1 at h1
    linarith
  refine ⟨hy0, fun k ↦ ?_⟩
  rw [Fin.eq_zero k]
  have hsp_lo : burgersSpatialBox.lo 0 = -1 := rfl
  have hsp_hi : burgersSpatialBox.hi 0 = 1 := rfl
  change burgersSpatialBox.lo 0 ≤ y 1 ∧ y 1 ≤ burgersSpatialBox.hi 0
  rw [hsp_lo, hsp_hi, hy1]
  exact ⟨by norm_num, le_rfl⟩

private lemma burgersWitness_pdeResidual_zero_pos :
    0 < pdeResidual burgersProblem.N_op
      (fun x ↦ burgersWitnessChain.realize Real.tanh x 0) ![0, 0] := by
  let u : (Fin 2 → ℝ) → ℝ := fun x ↦ burgersWitnessChain.realize Real.tanh x 0
  have hcd : ContDiff ℝ 2 (burgersWitnessANN.realize Real.tanh) :=
    (burgersWitnessANN.contDiff_realize Real.contDiff_tanh).of_le le_top
  have hdiff : DifferentiableAt ℝ (burgersWitnessANN.realize Real.tanh) ![0, 0] :=
    (hcd.differentiable (by decide) : Differentiable ℝ _) ![0, 0]
  have hcd2 : ContDiffAt ℝ 2 (burgersWitnessANN.realize Real.tanh) ![0, 0] := hcd.contDiffAt
  have hw0 := burgersWitnessL1_mulVec_single.1
  have hw1 := burgersWitnessL1_mulVec_single.2
  have hev0 := burgersWitnessL1_eval ![0, 0]
  have hy0 : burgersWitnessL1.eval ![0, 0] 0 = 3 := by
    rw [hev0.1]; norm_num
  have hy1 : burgersWitnessL1.eval ![0, 0] 1 = -3 := by
    rw [hev0.2]; norm_num
  have hfp0 : ∀ j : Fin 2,
      firstDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
        0 1 ![0, 0] (j.cast burgersWitnessANN_dimAt_one.symm) =
      (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
        (burgersWitnessL1.weight *ᵥ Pi.single 0 1) j := fun j ↦ by
    rw [firstDerivPost_succ burgersWitnessANN _ _ _ (by decide), firstDerivPost_zero,
      ANN.preAct_zero]
    rfl
  have hfp1 : ∀ j : Fin 2,
      firstDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
        1 1 ![0, 0] (j.cast burgersWitnessANN_dimAt_one.symm) =
      (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
        (burgersWitnessL1.weight *ᵥ Pi.single 1 1) j := fun j ↦ by
    rw [firstDerivPost_succ burgersWitnessANN _ _ _ (by decide), firstDerivPost_zero,
      ANN.preAct_zero]
    rfl
  have hsp1 : ∀ j : Fin 2,
      secondDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
        (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) 1 1 ![0, 0]
        (j.cast burgersWitnessANN_dimAt_one.symm) =
      -2 * Real.tanh (burgersWitnessL1.eval ![0, 0] j) *
        (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
        (burgersWitnessL1.weight *ᵥ Pi.single 1 1) j ^ 2 := fun j ↦ by
    rw [secondDerivPost_succ burgersWitnessANN _ _ _ _ (by decide), secondDerivPost_zero,
      firstDerivPost_zero, ANN.preAct_zero]
    change _ + _ * (burgersWitnessL1.weight *ᵥ 0) j = _
    rw [Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
    rfl
  have hp0 := congrFun (partialDeriv_realize_eq' burgersWitnessANN hasDerivAt_tanh_one_sub_sq
    0 ![0, 0]) 0
  have hp1 := congrFun (partialDeriv_realize_eq' burgersWitnessANN hasDerivAt_tanh_one_sub_sq
    1 ![0, 0]) 0
  have hp21 := congrFun (partialDeriv2_realize_eq' burgersWitnessANN hasDerivAt_tanh_one_sub_sq
    hasDerivAt_deriv_tanh 1 ![0, 0]) 0
  rw [partialDeriv_pi_apply hdiff 0 0] at hp0
  rw [partialDeriv_pi_apply hdiff 1 0] at hp1
  rw [partialDeriv2_pi_apply hcd2 1 0] at hp21
  have hmul : ∀ (u1 : Fin (burgersWitnessANN.dimAt 1) → ℝ) (u2 : Fin 2 → ℝ),
      (∀ j : Fin 2, u1 (j.cast burgersWitnessANN_dimAt_one.symm) = u2 j) →
      ((burgersWitnessANN.layerAt 1).weight *ᵥ u1)
          (Fin.cast burgersWitnessANN_dimAt_two.symm 0) =
        (burgersWitnessL2.weight *ᵥ u2) 0 := fun u1 u2 hu12 ↦ by
    change ∑ r : Fin (burgersWitnessANN.dimAt 1),
      (burgersWitnessANN.layerAt 1).weight (Fin.cast burgersWitnessANN_dimAt_two.symm 0) r *
        u1 r = ∑ r : Fin 2, burgersWitnessL2.weight 0 r * u2 r
    rw [← Equiv.sum_comp (finCongr burgersWitnessANN_dimAt_one.symm)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hr : (finCongr burgersWitnessANN_dimAt_one.symm r) =
          r.cast burgersWitnessANN_dimAt_one.symm := rfl
      rw [hr, hu12 r]
      rfl
  have hp0' : partialDeriv 0 u ![0, 0] =
      (burgersWitnessL2.weight *ᵥ fun j ↦ (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
        (burgersWitnessL1.weight *ᵥ Pi.single 0 1) j) 0 := by
    refine hp0.trans ?_
    rw [firstDerivOut_def, castVec_apply]
    change ((burgersWitnessANN.layerAt 1).weight *ᵥ
        firstDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 0 1 ![0, 0])
        (Fin.cast burgersWitnessANN_dimAt_two.symm 0) = _
    exact hmul _ _ hfp0
  have hp1' : partialDeriv 1 u ![0, 0] =
      (burgersWitnessL2.weight *ᵥ fun j ↦ (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
        (burgersWitnessL1.weight *ᵥ Pi.single 1 1) j) 0 := by
    refine hp1.trans ?_
    rw [firstDerivOut_def, castVec_apply]
    change ((burgersWitnessANN.layerAt 1).weight *ᵥ
        firstDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 1 1 ![0, 0])
        (Fin.cast burgersWitnessANN_dimAt_two.symm 0) = _
    exact hmul _ _ hfp1
  have hp21' : partialDeriv2 1 u ![0, 0] =
      (burgersWitnessL2.weight *ᵥ fun j ↦
        -2 * Real.tanh (burgersWitnessL1.eval ![0, 0] j) *
          (1 - Real.tanh (burgersWitnessL1.eval ![0, 0] j) ^ 2) *
          (burgersWitnessL1.weight *ᵥ Pi.single 1 1) j ^ 2) 0 := by
    refine hp21.trans ?_
    rw [secondDerivOut_def, castVec_apply]
    change ((burgersWitnessANN.layerAt 1).weight *ᵥ
        secondDerivPost burgersWitnessANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
          (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) 1 1 ![0, 0])
        (Fin.cast burgersWitnessANN_dimAt_two.symm 0) = _
    exact hmul _ _ hsp1
  have hdt : partialDeriv 0 u ![0, 0] = (1 / 40 : ℝ) * (1 - Real.tanh 3 ^ 2) := by
    rw [hp0', burgersWitnessL2_mulVec, hw0, hy0, hy1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.tanh_neg]
    ring
  have hdx : partialDeriv 1 u ![0, 0] = 0 := by
    rw [hp1', burgersWitnessL2_mulVec, hw1, hy0, hy1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.tanh_neg]
    ring
  have hdxx : partialDeriv2 1 u ![0, 0] = -(1 / 80 : ℝ) * Real.tanh 3 * (1 - Real.tanh 3 ^ 2) := by
    rw [hp21', burgersWitnessL2_mulVec, hw1, hy0, hy1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.tanh_neg]
    ring
  rw [burgersProblem_residual_eq, burgersResidual_def, hdt, hdx, hdxx, mul_zero, add_zero]
  have hnu_pos : 0 < burgersViscosity := by
    rw [burgersViscosity_def]; exact div_pos (by norm_num) Real.pi_pos
  have ht3 : 0 < Real.tanh 3 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 3)
  have hs3 : 0 < 1 - Real.tanh 3 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  nlinarith [mul_pos hnu_pos (mul_pos ht3 hs3)]

/-- End-to-end joint certification witness under standard Lean axioms: a non-degenerate
`2 → 2 → 1` `Real.tanh` network over `[0, 1] × [-1, 1]` certified by `∂`-CROWN with `N₀ = 1`
input split (`splitAllBoxes`), attaining positive finite tolerances `0 < δ₀ ≤ 2`, `0 < δ_b ≤ 1`,
`0 < ε ≤ 1`, global `IsGloballyCorrectPINN`, nonvanishing PDE residual at `(0, 0)`, and the
universal `NeuralNetwork.physicsLoss` bound across every finite collocation grid. -/
theorem exists_burgers_partialCrown_certified_pinn :
    ∃ (c : ANNChain 2 1) (δ0 δb ε : ℝ),
      0 < δ0 ∧ δ0 ≤ 2 ∧ 0 < δb ∧ δb ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      let u : (Fin 2 → ℝ) → ℝ := fun x ↦ c.realize Real.tanh x 0
      IsGloballyCorrectPINN burgersProblem δ0 δb ε u ∧
      pdeResidual burgersProblem.N_op u ![0, 0] ≠ 0 ∧
      ∀ {ι : Type*} [Fintype ι] (colloc_x : ι → Fin 2 → ℝ),
        (∀ q : ι, colloc_x q ∈ spaceTimeDomain burgersProblem.T burgersProblem.D_set) →
        NeuralNetwork.physicsLoss (pdeResidual burgersProblem.N_op) 0 colloc_x u ≤ ε := by
  let h0 : ∀ (k : ℕ) (j : Fin (burgersWitnessChain.dimAt (k + 1)))
      (n : Fin (burgersWitnessChain.dimAt k)), (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩
  let h01 : ∀ (k : ℕ) (j : Fin (burgersWitnessChain.dimAt (k + 1))),
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hmain := burgers_isGloballyCorrectPINN_of_partialCrown burgersWitnessChain
    0 le_rfl zero_le_one 0 le_rfl zero_le_one 0 le_rfl zero_le_one
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0
    h0 h0 h0 h0 h0 h0 h01 h01 le_rfl zero_le_one le_rfl zero_le_one
    splitAllBoxes [![0]] 1 (isValidDomainSplit_splitAllBoxes 1)
    splitAllBoxes (fun Bb ↦ [Bb.lo]) 0 (isValidDomainSplit_splitAllBoxes 2)
    splitAllBoxes [![0, 0]] 0 (isValidDomainSplit_splitAllBoxes 2)
  dsimp only at hmain
  set u : (Fin 2 → ℝ) → ℝ := fun x ↦ burgersWitnessChain.realize Real.tanh x 0
  set res0 := greedyInputBranching (fun xHat ↦ u (spaceTimeVec 0 xHat) - burgersProblem.u0 xHat)
    (burgersInitBounder burgersWitnessChain) splitAllBoxes [![0]] burgersSpatialBox 1
  set hb : (Fin 2 → ℝ) → ℝ := fun z ↦
    burgersProblem.a * u z + burgersProblem.b *
      spatialNormalDeriv burgersProblem.normalVec u (z 0) (Fin.tail z) -
      burgersProblem.ub (z 0) (Fin.tail z)
  set resBL := greedyInputBranching hb (burgersBoundaryBounder burgersWitnessChain) splitAllBoxes
    [burgersLeftBdBox.lo] burgersLeftBdBox 0
  set resBR := greedyInputBranching hb (burgersBoundaryBounder burgersWitnessChain) splitAllBoxes
    [burgersRightBdBox.lo] burgersRightBdBox 0
  set resF := greedyInputBranching (pdeResidual burgersProblem.N_op u)
    (burgersResidualBounder burgersWitnessChain 0 le_rfl zero_le_one 0 le_rfl zero_le_one
      0 le_rfl zero_le_one (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0)
    splitAllBoxes [![0, 0]] burgersSpaceTimeBox 0
  set δ0 := max (res0.1 ^ 2) (res0.2 ^ 2)
  set δb := max (max (resBL.1 ^ 2) (resBL.2 ^ 2)) (max (resBR.1 ^ 2) (resBR.2 ^ 2))
  set ε := max (resF.1 ^ 2) (resF.2 ^ 2)
  obtain ⟨hcert, _, hloss⟩ := hmain
  have hcert' := hcert
  rw [isGloballyCorrectPINN_def] at hcert'
  have hsp_lo : burgersSpatialBox.lo 0 = -1 := rfl
  have hsp_hi : burgersSpatialBox.hi 0 = 1 := rfl
  have hδ0_le : δ0 ≤ 2 := by
    have hb1 := greedyInputBranching_one_bounds
      (fun xHat ↦ u (spaceTimeVec 0 xHat) - burgersProblem.u0 xHat)
      (burgersInitBounder burgersWitnessChain) (isValidDomainSplit_splitAllBoxes 1) [![0]]
      burgersSpatialBox (fun B' hB' ↦ witness_burgersInitBounder_bounds hB')
    have hz_mem : burgersSpatialBox.mem ![0] := fun i ↦ by
      rw [Fin.eq_zero i]
      change burgersSpatialBox.lo 0 ≤ (![0] : Fin 1 → ℝ) 0 ∧
        (![0] : Fin 1 → ℝ) 0 ≤ burgersSpatialBox.hi 0
      rw [hsp_lo, hsp_hi, Matrix.cons_val_fin_one]
      norm_num
    have hsnd := greedyInputBranching_sound_on
      (fun xHat ↦ u (spaceTimeVec 0 xHat) - burgersProblem.u0 xHat)
      (burgersInitBounder burgersWitnessChain) (isValidDomainSplit_splitAllBoxes 1) [![0]]
      burgersSpatialBox (fun B' hsub' _ hx ↦ burgersInitBounder_sound burgersWitnessChain B'
        hsub' hx) 1 hz_mem
    have hlo : -1 ≤ res0.1 := hb1.1
    have hhi : res0.2 ≤ 6 / 5 := hb1.2
    have hle : res0.1 ≤ res0.2 := le_trans hsnd.1 hsnd.2
    exact max_le (by nlinarith) (by nlinarith)
  have hδ0_pos : 0 < δ0 := by
    have hm_mem : (![-1 / 2] : Fin 1 → ℝ) ∈ burgersProblem.D_set := fun i ↦ by
      rw [Fin.eq_zero i]
      change burgersSpatialBox.lo 0 ≤ (![-1 / 2] : Fin 1 → ℝ) 0 ∧
        (![-1 / 2] : Fin 1 → ℝ) 0 ≤ burgersSpatialBox.hi 0
      rw [hsp_lo, hsp_hi, Matrix.cons_val_fin_one]
      norm_num
    have hic := hcert'.1 ![-1 / 2] hm_mem
    have hu0 : burgersProblem.u0 ![-1 / 2] = 1 := by
      have h1 : burgersInit (-1 / 2) = burgersInitFun (-1 / 2) := by
        rw [burgersInitFun_def]; rfl
      change burgersInit (-1 / 2) = 1
      rw [h1, burgersInitFun_neg_half]
    have hubd : |u (spaceTimeVec 0 ![-1 / 2])| ≤ 1 / 10 := by
      dsimp only [u]
      rw [burgersWitness_realize_eval]
      have h0 : |Real.tanh (burgersWitnessL1.eval (spaceTimeVec 0 ![-1 / 2]) 0)| ≤ 1 :=
        abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
      have h1 : |Real.tanh (burgersWitnessL1.eval (spaceTimeVec 0 ![-1 / 2]) 1)| ≤ 1 :=
        abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
      have htri := abs_sub
        ((1 / 20 : ℝ) * Real.tanh (burgersWitnessL1.eval (spaceTimeVec 0 ![-1 / 2]) 0))
        ((1 / 20 : ℝ) * Real.tanh (burgersWitnessL1.eval (spaceTimeVec 0 ![-1 / 2]) 1))
      rw [abs_mul, abs_mul, show |(1 / 20 : ℝ)| = 1 / 20 by norm_num] at htri
      nlinarith
    rw [hu0] at hic
    have hdiff : (9 / 10 : ℝ) ≤ |u (spaceTimeVec 0 ![-1 / 2]) - 1| := by
      have hlo := (abs_le.mp hubd).1
      have hhi := (abs_le.mp hubd).2
      have := neg_le_abs (u (spaceTimeVec 0 ![-1 / 2]) - 1)
      linarith
    have hsq : (0 : ℝ) < |u (spaceTimeVec 0 ![-1 / 2]) - 1| ^ 2 := by positivity
    exact lt_of_lt_of_le hsq hic
  have hδb_le : δb ≤ 1 := by
    have hL : resBL = burgersBoundaryBounder burgersWitnessChain burgersLeftBdBox :=
      greedyInputBranching_zero _ _ _ _ _
    have hR : resBR = burgersBoundaryBounder burgersWitnessChain burgersRightBdBox :=
      greedyInputBranching_zero _ _ _ _ _
    have hcL := (crownTanh_witness_bounds witness_leftBd_sub).2
    have hcR := (crownTanh_witness_bounds witness_rightBd_sub).2
    have hmL : burgersLeftBdBox.mem ![0, -1] := fun i ↦ by
      fin_cases i
      · rw [burgersLeftBdBox_lo, burgersLeftBdBox_hi]; change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num
      · rw [burgersLeftBdBox_lo, burgersLeftBdBox_hi]
        change (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ -1; norm_num
    have hmR : burgersRightBdBox.mem ![0, 1] := fun i ↦ by
      fin_cases i
      · rw [burgersRightBdBox_lo, burgersRightBdBox_hi]
        change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; norm_num
      · rw [burgersRightBdBox_lo, burgersRightBdBox_hi]
        change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num
    have hsL := burgersBoundaryBounder_sound burgersWitnessChain burgersLeftBdBox hmL
    have hsR := burgersBoundaryBounder_sound burgersWitnessChain burgersRightBdBox hmR
    have hL_le : resBL.1 ≤ resBL.2 := by rw [hL]; exact le_trans hsL.1 hsL.2
    have hR_le : resBR.1 ≤ resBR.2 := by rw [hR]; exact le_trans hsR.1 hsR.2
    have hL0 : 0 ≤ resBL.1 := by rw [hL, burgersBoundaryBounder_def]; exact hcL.1
    have hL1 : resBL.2 ≤ 1 / 5 := by rw [hL, burgersBoundaryBounder_def]; exact hcL.2
    have hR0 : 0 ≤ resBR.1 := by rw [hR, burgersBoundaryBounder_def]; exact hcR.1
    have hR1 : resBR.2 ≤ 1 / 5 := by rw [hR, burgersBoundaryBounder_def]; exact hcR.2
    exact max_le (max_le (by nlinarith) (by nlinarith)) (max_le (by nlinarith) (by nlinarith))
  have hδb_pos : 0 < δb := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 burgersProblem.T := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (![1] : Fin 1 → ℝ) ∈ burgersProblem.boundaryD := Or.inr rfl
    have hbc := hcert'.2.1 0 h0_mem ![1] h1_mem
    have ha : burgersProblem.a = 1 := rfl
    have hb0 : burgersProblem.b = 0 := rfl
    have hub : burgersProblem.ub 0 ![1] = 0 := rfl
    have hst : spaceTimeVec 0 ![1] = ![0, 1] := by
      ext i; fin_cases i
      · exact spaceTimeVec_zero 0 ![1]
      · exact spaceTimeVec_succ 0 ![1] 0
    rw [ha, hb0, hub, hst, one_mul, zero_mul, add_zero, sub_zero] at hbc
    have hu_pos : 0 < u ![0, 1] := by
      dsimp only [u]
      rw [burgersWitness_realize_eval]
      have hev := burgersWitnessL1_eval ![0, 1]
      have hy0 : burgersWitnessL1.eval ![0, 1] 0 = 13 / 4 := by
        rw [hev.1]; norm_num
      have hy1 : burgersWitnessL1.eval ![0, 1] 1 = -11 / 4 := by
        rw [hev.2]; norm_num
      rw [hy0, hy1]
      have ht0 : 0 < Real.tanh (13 / 4) := by
        simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 13 / 4)
      have ht1 : Real.tanh (-11 / 4) < 0 :=
        Real.tanh_neg_iff.mpr (by norm_num)
      linarith
    have hsq : 0 < |u ![0, 1]| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr hu_pos.ne')
    exact lt_of_lt_of_le hsq hbc
  have hres0_ne : pdeResidual burgersProblem.N_op u ![0, 0] ≠ 0 :=
    burgersWitness_pdeResidual_zero_pos.ne'
  have hε_pos : 0 < ε := by
    have hmem : (![0, 0] : Fin 2 → ℝ) ∈ spaceTimeDomain burgersProblem.T burgersProblem.D_set := by
      rw [mem_spaceTimeDomain_iff]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
      rw [Fin.eq_zero i]
      change burgersSpatialBox.lo 0 ≤ Fin.tail (![0, 0] : Fin 2 → ℝ) 0 ∧
        Fin.tail (![0, 0] : Fin 2 → ℝ) 0 ≤ burgersSpatialBox.hi 0
      rw [hsp_lo, hsp_hi]
      change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      norm_num
    have hsq : 0 < |pdeResidual burgersProblem.N_op u ![0, 0]| ^ 2 :=
      sq_pos_of_ne_zero (abs_ne_zero.mpr hres0_ne)
    exact lt_of_lt_of_le hsq (hcert'.2.2 ![0, 0] hmem)
  have hε_le : ε ≤ 1 := by
    have hFeq : resF = burgersResidualBounder burgersWitnessChain 0 le_rfl zero_le_one
        0 le_rfl zero_le_one 0 le_rfl zero_le_one (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 burgersSpaceTimeBox :=
      greedyInputBranching_zero _ _ _ _ _
    have hbd := witness_residualBounder_bounds
    have hz_mem : burgersSpaceTimeBox.mem ![0, 0] := by
      change (spaceTimeBox 1 zero_le_one burgersSpatialBox).mem ![0, 0]
      rw [mem_spaceTimeBox_iff, mem_spaceTimeDomain_iff]
      refine ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
      rw [Fin.eq_zero i]
      change burgersSpatialBox.lo 0 ≤ Fin.tail (![0, 0] : Fin 2 → ℝ) 0 ∧
        Fin.tail (![0, 0] : Fin 2 → ℝ) 0 ≤ burgersSpatialBox.hi 0
      rw [hsp_lo, hsp_hi]
      change (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      norm_num
    have hsnd := burgersResidualBounder_sound burgersWitnessChain 0 le_rfl zero_le_one
      0 le_rfl zero_le_one 0 le_rfl zero_le_one (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 h0 h0 h0 h0 h0 h0 h01 h01 le_rfl zero_le_one
      le_rfl zero_le_one burgersSpaceTimeBox hz_mem
    have hlo : -(1 / 2 : ℝ) ≤ resF.1 := by rw [hFeq]; exact hbd.1
    have hhi : resF.2 ≤ 1 / 2 := by rw [hFeq]; exact hbd.2
    have hle : resF.1 ≤ resF.2 := by rw [hFeq]; exact le_trans hsnd.1 hsnd.2
    exact max_le (by nlinarith) (by nlinarith)
  exact ⟨burgersWitnessChain, δ0, δb, ε, hδ0_pos, hδ0_le, hδb_pos, hδb_le, hε_pos, hε_le,
    hcert, hres0_ne, hloss⟩

end

end Papers.arxiv_2305_10157
