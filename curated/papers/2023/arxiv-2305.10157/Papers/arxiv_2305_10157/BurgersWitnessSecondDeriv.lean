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

public import Papers.arxiv_2305_10157.BurgersWitnessCrown

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Burgers Certification Witness: Second-Order `∂`-CROWN Bounds (`arXiv:2305.10157v1`)

Proves stage-`0` reduction of `secondDerivLayerStep` (`secondDerivLayerStep_zero_eval`) and
bounds `tanhSecondDerivBound` (`witness_tanhSecondDerivBound_bounds`) for the concrete `2 → 2 → 1`
`Real.tanh` witness network `burgersWitnessANN` over any sub-box `B ⊆ [0, 1] × [-1, 1]`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

private lemma four_lt_exp_two_cert : (4 : ℝ) < Real.exp 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  rw [show Real.exp 2 = Real.exp 1 ^ 2 from by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith

private lemma tanhSecondDerivInflectPos_lt_two_cert : tanhSecondDerivInflectPos < 2 := by
  have h2 : Real.sqrt (2 / 3 : ℝ) < 5 / 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he2 : (4 : ℝ) < Real.exp 2 := four_lt_exp_two_cert
  have hinv_eq : (Real.exp 2)⁻¹ * Real.exp 2 = 1 := inv_mul_cancel₀ (Real.exp_pos 2).ne'
  have hinv_pos : 0 < (Real.exp 2)⁻¹ := inv_pos.mpr (Real.exp_pos 2)
  have hth2 : (15 / 17 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hden : 0 < (Real.exp 2 + (Real.exp 2)⁻¹) / 2 := by positivity
    rw [lt_div_iff₀ hden]; nlinarith
  exact Real.tanh_strictMono.lt_iff_lt.mp (by rw [tanh_tanhSecondDerivInflectPos]; linarith)

private lemma secondDerivLayerStep_zero_eval (Φ : ANN) {σ σ' σ'' : ℝ → ℝ}
    (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ σ {x | B.mem x})
    (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation σ'' ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
    (jacBound : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
    (i : Fin Φ.inDim) (x : Fin Φ.inDim → ℝ) (j : Fin (Φ.dimAt 1)) :
    let i0 : Fin (Φ.dimAt 0) := i.cast Φ.dimAt_zero.symm
    let z1Bound := firstDerivHiddenBound Φ B P rel1 η₁ ζ₁ i
    let step0 := secondDerivLayerStep Φ B P z1Bound jacBound rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0
    step0.lowerEval 0 x j =
        ((Φ.layerAt 0).weight j i0) ^ 2 * (secondDerivSigma2Bound Φ P rel2 0).lowerEval x j ∧
      step0.upperEval 0 x j =
        ((Φ.layerAt 0).weight j i0) ^ 2 * (secondDerivSigma2Bound Φ P rel2 0).upperEval x j := by
  intro i0 z1Bound step0
  let w : ℝ := (Φ.layerAt 0).weight j i0
  let E := secondDerivWeightedFirstBound Φ z1Bound 0
  let H := secondDerivSigma2Bound Φ P rel2 0
  have hz1_matL : (z1Bound 0).matL = 0 := firstDerivHiddenBound_zero_matL Φ B P rel1 η₁ ζ₁ i
  have hz1_matU : (z1Bound 0).matU = 0 := firstDerivHiddenBound_zero_matU Φ B P rel1 η₁ ζ₁ i
  have hz1_matL_row : ∀ r : Fin (Φ.dimAt 0), (z1Bound 0).matL r = 0 := fun r ↦ by
    rw [hz1_matL]; rfl
  have hz1_matU_row : ∀ r : Fin (Φ.dimAt 0), (z1Bound 0).matU r = 0 := fun r ↦ by
    rw [hz1_matU]; rfl
  have hz1_biasL : (z1Bound 0).biasL = Pi.single i0 1 :=
    firstDerivHiddenBound_zero_biasL Φ B P rel1 η₁ ζ₁ i
  have hz1_biasU : (z1Bound 0).biasU = Pi.single i0 1 :=
    firstDerivHiddenBound_zero_biasU Φ B P rel1 η₁ ζ₁ i
  have hz1_sound : (z1Bound 0).IsSoundOn (fun _ ↦ Pi.single i0 (1 : ℝ)) {y | B.mem y} := by
    intro y _ r
    rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
      hz1_matL_row r, hz1_matU_row r, hz1_biasL, hz1_biasU, zero_dotProduct, zero_add]
    exact ⟨le_rfl, le_rfl⟩
  have hE_matL : E.matL = 0 := by
    dsimp [E]; rw [secondDerivWeightedFirstBound_matL, hz1_matL, hz1_matU, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]
  have hE_matU : E.matU = 0 := by
    dsimp [E]; rw [secondDerivWeightedFirstBound_matU, hz1_matL, hz1_matU, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]
  have hE0L : E.matL j = 0 := by rw [hE_matL]; rfl
  have hE0U : E.matU j = 0 := by rw [hE_matU]; rfl
  have hE_bias : E.biasL j = w ∧ E.biasU j = w := by
    have hdot : (matPos (Φ.layerAt 0).weight *ᵥ Pi.single i0 (1 : ℝ) +
        matNeg (Φ.layerAt 0).weight *ᵥ Pi.single i0 (1 : ℝ)) j = w := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, matPos_apply, matNeg_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact NumericalAnalysis.posPart_add_negPart w
    dsimp [E]
    rw [secondDerivWeightedFirstBound_biasL, secondDerivWeightedFirstBound_biasU,
      hz1_biasL, hz1_biasU]
    exact ⟨hdot, hdot⟩
  have hE_sound : E.IsSoundOn (fun _ ↦ (Φ.layerAt 0).weight *ᵥ Pi.single i0 (1 : ℝ))
      {y | B.mem y} :=
    secondDerivWeightedFirstBound_sound Φ z1Bound hz1_sound
  have hθ_box : (secondDerivWeightedFirstBox Φ z1Bound B 0).lo j = w ∧
      (secondDerivWeightedFirstBox Φ z1Bound B 0).hi j = w := by
    have h0L : B.affineBoxMin (E.matL j) (E.biasL j) = w := by
      rw [hE0L, hE_bias.1, IntervalBox.affineBoxMin_def]; simp [vecPos_def, vecNeg_def]
    have h0U : B.affineBoxMax (E.matU j) (E.biasU j) = w := by
      rw [hE0U, hE_bias.2, IntervalBox.affineBoxMax_def]; simp [vecPos_def, vecNeg_def]
    rw [secondDerivWeightedFirstBox_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq B E hE_sound j]
    exact ⟨h0L, h0U⟩
  have hz1_box : (z1Bound 0).concretize B = firstDerivHiddenBox Φ B P rel1 η₁ ζ₁ i 0 :=
    firstDerivHiddenBound_concretize_eq Φ B P rel1 η₁ ζ₁ i 0
  have hmix : (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).lowerEval x i0 =
        w ^ 2 * H.lowerEval x j ∧
      (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).upperEval x i0 =
        w ^ 2 * H.upperEval x j := by
    have hmL0_2 : mixedLo0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 * w +
        mixedLo2 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 = 0 := by
      rw [mixedLo0_def, mixedLo2_def, secondDerivUpsilonL_def, secondDerivUpsilonL_def,
        hθ_box.1, hθ_box.2, secondDerivNuU0_eq, secondDerivNuU2_eq, secondDerivNuL0_eq,
        secondDerivNuL2_eq]
      ring
    have hmU0_2 : mixedUp0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 * w +
        mixedUp2 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 = 0 := by
      rw [mixedUp0_def, mixedUp2_def, secondDerivUpsilonU_def, secondDerivUpsilonU_def,
        hθ_box.1, hθ_box.2, secondDerivNuU0_eq, secondDerivNuU2_eq, secondDerivNuL0_eq,
        secondDerivNuL2_eq]
      ring
    have hmL1 : mixedLo1 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 = w ^ 2 := by
      rw [mixedLo1_def, secondDerivUpsilonL_def, hθ_box.1, hθ_box.2, secondDerivNuU1_eq,
        secondDerivNuL1_eq]
      have hpa := NumericalAnalysis.posPart_add_negPart w
      have hring : (τ₂ 0 j * w + (1 - τ₂ 0 j) * w) * NumericalAnalysis.posPart w +
          (ρ₂ 0 j * w + (1 - ρ₂ 0 j) * w) * NumericalAnalysis.negPart w =
          w * (NumericalAnalysis.posPart w + NumericalAnalysis.negPart w) := by ring
      rw [hring, hpa, sq]
    have hmU1 : mixedUp1 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 = w ^ 2 := by
      rw [mixedUp1_def, secondDerivUpsilonU_def, hθ_box.1, hθ_box.2, secondDerivNuU1_eq,
        secondDerivNuL1_eq]
      have hpa := NumericalAnalysis.posPart_add_negPart w
      have hring : (ρ₂ 0 j * w + (1 - ρ₂ 0 j) * w) * NumericalAnalysis.posPart w +
          (τ₂ 0 j * w + (1 - τ₂ 0 j) * w) * NumericalAnalysis.negPart w =
          w * (NumericalAnalysis.posPart w + NumericalAnalysis.negPart w) := by ring
      rw [hring, hpa, sq]
    have hpL : NumericalAnalysis.posPart (mixedLo0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0) * w +
        NumericalAnalysis.negPart (mixedLo0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0) * w =
        mixedLo0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 * w := by
      rw [← add_mul, NumericalAnalysis.posPart_add_negPart]
    have hpU : NumericalAnalysis.posPart (mixedUp0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0) * w +
        NumericalAnalysis.negPart (mixedUp0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0) * w =
        mixedUp0 Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j i0 * w := by
      rw [← add_mul, NumericalAnalysis.posPart_add_negPart]
    refine ⟨?_, ?_⟩
    · simp only [AffineVecBound.lowerEval_apply, layerMixedDerivBound_matL,
        layerMixedDerivBound_biasL, hmL1, NumericalAnalysis.posPart_of_nonneg (sq_nonneg w),
        NumericalAnalysis.negPart_of_nonneg (sq_nonneg w)]
      rw [show secondDerivSigma2Bound Φ P rel2 0 = H from rfl,
        show secondDerivWeightedFirstBound Φ z1Bound 0 = E from rfl, hE0L, hE0U]
      simp only [smul_zero, add_zero, zero_add, zero_smul, smul_dotProduct, smul_eq_mul,
        hE_bias.1, hE_bias.2, zero_mul]
      linarith [hmL0_2, hpL]
    · simp only [AffineVecBound.upperEval_apply, layerMixedDerivBound_matU,
        layerMixedDerivBound_biasU, hmU1, NumericalAnalysis.posPart_of_nonneg (sq_nonneg w),
        NumericalAnalysis.negPart_of_nonneg (sq_nonneg w)]
      rw [show secondDerivSigma2Bound Φ P rel2 0 = H from rfl,
        show secondDerivWeightedFirstBound Φ z1Bound 0 = E from rfl, hE0L, hE0U]
      simp only [smul_zero, add_zero, zero_add, zero_smul, smul_dotProduct, smul_eq_mul,
        hE_bias.1, hE_bias.2, zero_mul]
      linarith [hmU0_2, hpU]
  rw [HybridLayerStep.lowerEval_apply, HybridLayerStep.upperEval_apply]
  have hlo : ∀ n : Fin (Φ.dimAt 0),
      step0.beta0 j n * 0 + step0.beta3 j n ⬝ᵥ x + step0.beta4 j n =
        if n = i0 then
          (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).lowerEval x i0
        else 0 := fun n ↦ by
    dsimp only [step0]
    simp only [secondDerivLayerStep_def, secondDerivLayerStepAt_beta3, secondDerivLayerStepAt_beta4,
      secondDerivHiddenBox_zero_lo, secondDerivHiddenBox_zero_hi, hz1_box,
      firstDerivHiddenBox_zero_lo, firstDerivHiddenBox_zero_hi, hz1_matL_row, hz1_matU_row,
      hz1_biasL, hz1_biasU, secondDerivBeta5_def, secondDerivBeta6_def, secondDerivBeta0_eq,
      secondDerivBeta1_eq, secondDerivBeta3_eq, secondDerivBeta4_eq, Pi.zero_apply]
    by_cases hn : n = i0
    · subst hn
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) i0 = 1 := Pi.single_eq_same i0 1
      rw [hp, AffineVecBound.lowerEval_apply]
      have h1 : ζ₂ 0 j i0 * 1 + (1 - ζ₂ 0 j i0) * 1 = 1 := by ring
      have h0 : δ₂ 0 j i0 * 0 + (1 - δ₂ 0 j i0) * 0 = 0 := by ring
      rw [h1, h0, NumericalAnalysis.posPart_of_nonneg zero_le_one,
        NumericalAnalysis.negPart_of_nonneg zero_le_one,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [smul_zero, add_zero, zero_add, one_smul, zero_smul, zero_mul, mul_zero,
        one_mul, sub_zero, ↓reduceIte]
      let mBox := (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).concretize B
      have hpa := NumericalAnalysis.posPart_add_negPart
        (ζ₂ 0 j i0 * mBox.lo i0 + (1 - ζ₂ 0 j i0) * mBox.hi i0)
      linarith [hpa]
    · have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) n = 0 := Pi.single_eq_of_ne hn 1
      rw [hp]
      have h0a : ζ₂ 0 j n * 0 + (1 - ζ₂ 0 j n) * 0 = 0 := by ring
      have h0b : δ₂ 0 j n * 0 + (1 - δ₂ 0 j n) * 0 = 0 := by ring
      rw [h0a, h0b, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [smul_zero, zero_smul, add_zero, zero_mul, mul_zero, zero_dotProduct, hn,
        ↓reduceIte]
      ring
  have hhi : ∀ n : Fin (Φ.dimAt 0),
      step0.alpha0 j n * 0 + step0.alpha3 j n ⬝ᵥ x + step0.alpha4 j n =
        if n = i0 then
          (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).upperEval x i0
        else 0 := fun n ↦ by
    dsimp only [step0]
    simp only [secondDerivLayerStep_def, secondDerivLayerStepAt_alpha3,
      secondDerivLayerStepAt_alpha4, secondDerivHiddenBox_zero_lo, secondDerivHiddenBox_zero_hi,
      hz1_box, firstDerivHiddenBox_zero_lo, firstDerivHiddenBox_zero_hi, hz1_matL_row, hz1_matU_row,
      hz1_biasL, hz1_biasU, secondDerivAlpha5_def, secondDerivAlpha6_def, secondDerivAlpha0_eq,
      secondDerivAlpha1_eq, secondDerivAlpha3_eq, secondDerivAlpha4_eq, Pi.zero_apply]
    by_cases hn : n = i0
    · subst hn
      have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) i0 = 1 := Pi.single_eq_same i0 1
      rw [hp, AffineVecBound.upperEval_apply]
      have h1 : η₂ 0 j i0 * 1 + (1 - η₂ 0 j i0) * 1 = 1 := by ring
      have h0 : γ₂ 0 j i0 * 0 + (1 - γ₂ 0 j i0) * 0 = 0 := by ring
      rw [h1, h0, NumericalAnalysis.posPart_of_nonneg zero_le_one,
        NumericalAnalysis.negPart_of_nonneg zero_le_one,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [smul_zero, add_zero, zero_add, one_smul, zero_smul, zero_mul, mul_zero,
        one_mul, sub_zero, ↓reduceIte]
      let mBox := (layerMixedDerivBound Φ B P z1Bound rel2 0 (ρ₂ 0) (τ₂ 0) j).concretize B
      have hpa := NumericalAnalysis.posPart_add_negPart
        (η₂ 0 j i0 * mBox.hi i0 + (1 - η₂ 0 j i0) * mBox.lo i0)
      linarith [hpa]
    · have hp : (Pi.single i0 (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) n = 0 := Pi.single_eq_of_ne hn 1
      rw [hp]
      have h0a : η₂ 0 j n * 0 + (1 - η₂ 0 j n) * 0 = 0 := by ring
      have h0b : γ₂ 0 j n * 0 + (1 - γ₂ 0 j n) * 0 = 0 := by ring
      rw [h0a, h0b, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp only [smul_zero, zero_smul, add_zero, zero_mul, mul_zero, zero_dotProduct, hn,
        ↓reduceIte]
      ring
  simp only [Pi.zero_apply]
  simp only [hlo, hhi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hmix

private lemma tanhSecondDerivRelaxation_witness_abs_le {l u y : ℝ}
    (hreg : l ≥ tanhSecondDerivInflectPos ∨ u ≤ tanhSecondDerivInflectNeg) (hlu : l ≤ u)
    (hw : u - l ≤ 1) (hy : y ∈ Set.Icc l u) (αU αL : ℝ)
    (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1) :
    |(tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).lower.eval y| ≤ 4 ∧
      |(tanhSecondDerivRelaxation αU hU0 hU1 αL hL0 hL1 l u hlu).upper.eval y| ≤ 4 := by
  have h2b : ∀ z : ℝ, |tanhSecondDeriv z| ≤ 2 := fun z ↦ by
    rw [tanhSecondDeriv_def]
    have ht : |Real.tanh z| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh z).le, (Real.tanh_lt_one z).le⟩
    have hs : 0 ≤ 1 - Real.tanh z ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hs1 : 1 - Real.tanh z ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh z)]
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hs]
    nlinarith [abs_nonneg (Real.tanh z)]
  have h3b : ∀ z : ℝ, |tanhThirdDeriv z| ≤ 4 := fun z ↦ by
    rw [tanhThirdDeriv_def]
    have hs : 0 ≤ 1 - Real.tanh z ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hs1 : 1 - Real.tanh z ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh z)]
    have hp : |-2 + 6 * Real.tanh z ^ 2| ≤ 4 := by
      have hsq : 0 ≤ Real.tanh z ^ 2 := sq_nonneg _
      have hsq1 : Real.tanh z ^ 2 ≤ 1 := by
        nlinarith [(Real.neg_one_lt_tanh z).le, (Real.tanh_lt_one z).le]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg hs]
    nlinarith [abs_nonneg (-2 + 6 * Real.tanh z ^ 2)]
  have hsec := witness_secantLine_mem_Icc (f := tanhSecondDeriv) (a := -2) (b := 2)
    (fun z _ ↦ abs_le.mp (h2b z)) hy
  set d := (l + u) / 2
  have hyd : |y - d| ≤ 1 / 2 := abs_le.mpr
    ⟨by dsimp [d]; linarith [hy.1], by dsimp [d]; linarith [hy.2]⟩
  have htan := witness_tangentLine_abs_le (f := tanhSecondDeriv) (f' := tanhThirdDeriv)
    (h2b d) (h3b d) hyd (by norm_num)
  rcases hreg with hl | hu
  · have hchar := tanhSecondDerivRelaxation_of_pos_le αU αL hU0 hU1 hL0 hL1 hlu hl
    rw [hchar.1, hchar.2]
    exact ⟨abs_le.mpr ⟨by linarith [hsec.1], by linarith [hsec.2]⟩, le_trans htan (by norm_num)⟩
  · have hchar := tanhSecondDerivRelaxation_of_le_neg αU αL hU0 hU1 hL0 hL1 hlu hu
    rw [hchar.1, hchar.2]
    exact ⟨le_trans htan (by norm_num), abs_le.mpr ⟨by linarith [hsec.1], by linarith [hsec.2]⟩⟩

lemma witness_tanhSecondDerivBound_bounds {B : IntervalBox 2}
    (hsub : ∀ y, B.mem y → burgersSpaceTimeBox.mem y)
    (αD : ℝ) (hD0 : 0 ≤ αD) (hD1 : αD ≤ 1)
    (αU : ℝ) (hU0 : 0 ≤ αU) (hU1 : αU ≤ 1)
    (αL : ℝ) (hL0 : 0 ≤ αL) (hL1 : αL ≤ 1)
    (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (burgersWitnessANN.dimAt (k + 1)) →
      Fin (burgersWitnessANN.dimAt k) → ℝ)
    (ρ₂ τ₂ : ∀ k : ℕ, Fin (burgersWitnessANN.dimAt (k + 1)) → ℝ)
    (i : Fin 2) :
    ∀ x : Fin 2 → ℝ, B.mem x →
      |(tanhSecondDerivBound burgersWitnessANN B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).lowerEval x 0| ≤ 1 / 40 ∧
      |(tanhSecondDerivBound burgersWitnessANN B αD hD0 hD1 αU hU0 hU1 αL hL0 hL1
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i).upperEval x 0| ≤ 1 / 40 := by
  have hbox0 := witness_preAct_zero_box_bounds hsub
  set P := PreActivationBounds.ofCrownTanh burgersWitnessANN B
  set rel1 := tanhDerivRel burgersWitnessANN P αD hD0 hD1
  set rel2 := tanhSecondDerivRel burgersWitnessANN P αU hU0 hU1 αL hL0 hL1
  let i₀ : Fin (burgersWitnessANN.dimAt 1) := ⟨0, by decide⟩
  let i₁ : Fin (burgersWitnessANN.dimAt 1) := ⟨1, by decide⟩
  have hsum1 : ∀ f : Fin (burgersWitnessANN.dimAt 1) → ℝ,
      (∑ j, f j) = f i₀ + f i₁ := fun f ↦ by
    have h := Equiv.sum_comp (finCongr burgersWitnessANN_dimAt_one.symm) f
    rw [Fin.sum_univ_two] at h
    exact h.symm
  have hInfPos : tanhSecondDerivInflectPos < 11 / 4 :=
    lt_trans tanhSecondDerivInflectPos_lt_two_cert (by norm_num)
  have hInfNeg : -11 / 4 < tanhSecondDerivInflectNeg := by
    rw [tanhSecondDerivInflectNeg_def]; linarith
  have hsig_pt : ∀ (x : Fin 2 → ℝ) (hx : B.mem x) (j : Fin (burgersWitnessANN.dimAt 1)),
      |(secondDerivSigma2Bound burgersWitnessANN P rel2 0).lowerEval x j| ≤ 4 ∧
      |(secondDerivSigma2Bound burgersWitnessANN P rel2 0).upperEval x j| ≤ 4 := by
    intro x hx j
    have hpre_eq := witness_preAct_zero_linBounds B x j
    dsimp only at hpre_eq
    rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply] at hpre_eq
    set y := burgersWitnessL1.eval x (j.cast burgersWitnessANN_dimAt_one)
    have hy_mem : y ∈ Set.Icc ((P.boxBounds 0).lo j) ((P.boxBounds 0).hi j) := by
      have hbox := P.box_sound 0 x hx j
      rw [ANN.preAct_zero] at hbox
      exact hbox
    have hrel_abs : |(rel2 0 j).lower.eval y| ≤ 4 ∧ |(rel2 0 j).upper.eval y| ≤ 4 := by
      rcases burgersWitness_fin_dim1_cases j with rfl | rfl
      · simpa only [rel2, tanhSecondDerivRel_apply] using
          tanhSecondDerivRelaxation_witness_abs_le (Or.inl (le_trans hInfPos.le hbox0.1.1))
            ((P.boxBounds 0).le i₀) (by linarith [hbox0.1.1, hbox0.1.2]) hy_mem αU αL
            hU0 hU1 hL0 hL1
      · simpa only [rel2, tanhSecondDerivRel_apply] using
          tanhSecondDerivRelaxation_witness_abs_le (Or.inr (le_trans hbox0.2.2 hInfNeg.le))
            ((P.boxBounds 0).le i₁) (by linarith [hbox0.2.1, hbox0.2.2]) hy_mem αU αL
            hU0 hU1 hL0 hL1
    have hmat_eq : (P.linBounds 0).matL j = (P.linBounds 0).matU j ∧
        (P.linBounds 0).biasL j = (P.linBounds 0).biasU j := by
      have hP : P.linBounds 0 = (AffineVecBound.id (burgersWitnessChain.dimAt 1)).affineStep
          (burgersWitnessChain.layerAt 0) := by
        rw [PreActivationBounds.ofCrownTanh_linBounds, crownPreActBound_def, crownBackprop_zero]
      rw [hP]
      exact ⟨by simp, by simp⟩
    have hmL : (secondDerivSigma2Bound burgersWitnessANN P rel2 0).matL j =
        NumericalAnalysis.posPart ((rel2 0 j).lower.slope) • (P.linBounds 0).matL j +
          NumericalAnalysis.negPart ((rel2 0 j).lower.slope) • (P.linBounds 0).matU j := by
      ext r; simp
    have hmU : (secondDerivSigma2Bound burgersWitnessANN P rel2 0).matU j =
        NumericalAnalysis.posPart ((rel2 0 j).upper.slope) • (P.linBounds 0).matU j +
          NumericalAnalysis.negPart ((rel2 0 j).upper.slope) • (P.linBounds 0).matL j := by
      ext r; simp
    have hL_eval : (secondDerivSigma2Bound burgersWitnessANN P rel2 0).lowerEval x j =
        (rel2 0 j).lower.eval y := by
      rw [AffineVecBound.lowerEval_apply, hmL, secondDerivSigma2Bound_biasL_apply,
        witness_eval_exact_affine hmat_eq.1 hmat_eq.2 hpre_eq.1, AffineFun.eval_def]
    have hU_eval : (secondDerivSigma2Bound burgersWitnessANN P rel2 0).upperEval x j =
        (rel2 0 j).upper.eval y := by
      rw [AffineVecBound.upperEval_apply, hmU, secondDerivSigma2Bound_biasU_apply,
        witness_eval_exact_affine hmat_eq.1.symm hmat_eq.2.symm hpre_eq.2, AffineFun.eval_def]
    rw [hL_eval, hU_eval]
    exact hrel_abs
  have hw2_0 : outputWeightMatrix burgersWitnessANN 0 i₀ = 1 / 20 :=
    burgersWitness_outputWeight.1
  have hw2_1 : outputWeightMatrix burgersWitnessANN 0 i₁ = -1 / 20 :=
    burgersWitness_outputWeight.2
  have hw1_sq : ∀ j : Fin (burgersWitnessANN.dimAt 1),
      ((burgersWitnessANN.layerAt 0).weight j
        (i.cast burgersWitnessANN_dimAt_zero.symm)) ^ 2 = 1 / 16 := fun j ↦
    burgersWitnessL1_weight_sq (j.cast burgersWitnessANN_dimAt_one) i
  intro x hx
  let W : Matrix (Fin 1) (Fin (burgersWitnessANN.dimAt 1)) ℝ :=
    outputWeightMatrix burgersWitnessANN
  have hstep : hybridBackprop burgersWitnessANN.dimAt
        (secondDerivLayerStep burgersWitnessANN B P
          (firstDerivHiddenBound burgersWitnessANN B P rel1 η₁ ζ₁ i)
          (layerJacobianBound burgersWitnessANN P rel1) rel2
          η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂)
        (burgersWitnessANN.length - 1)
        (HybridLinearBound.ofReadout (outputWeightMatrix burgersWitnessANN)) =
      (HybridLinearBound.ofReadout W).stepBackward
        (secondDerivLayerStep burgersWitnessANN B P
          (firstDerivHiddenBound burgersWitnessANN B P rel1 η₁ ζ₁ i)
          (layerJacobianBound burgersWitnessANN P rel1) rel2
          η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0) :=
    (hybridBackprop_succ _ _ 0 _).trans (hybridBackprop_zero _ _ _)
  rw [tanhSecondDerivBound_def, secondDerivEndToEndBound_def, secondDerivBound_def,
    HybridLinearBound.toAffineVecBound_lowerEval, HybridLinearBound.toAffineVecBound_upperEval,
    secondDerivHybridBound_def, hybridBackpropReadout_def]
  dsimp only
  rw [hstep]
  have hrb := witness_ofReadout_stepBackward_eval W
    (secondDerivLayerStep burgersWitnessANN B P
      (firstDerivHiddenBound burgersWitnessANN B P rel1 η₁ ζ₁ i)
      (layerJacobianBound burgersWitnessANN P rel1) rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0)
    0 x 0
  rw [hrb.1, hrb.2, hsum1, hsum1]
  have hs0 := secondDerivLayerStep_zero_eval burgersWitnessANN B P rel1 rel2
    (layerJacobianBound burgersWitnessANN P rel1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i x i₀
  have hs1 := secondDerivLayerStep_zero_eval burgersWitnessANN B P rel1 rel2
    (layerJacobianBound burgersWitnessANN P rel1) η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i x i₁
  dsimp only at hs0 hs1
  rw [hs0.1, hs0.2, hs1.1, hs1.2, hw1_sq i₀, hw1_sq i₁]
  have h0 := hsig_pt x hx i₀
  have h1 := hsig_pt x hx i₁
  have hW0 : W 0 i₀ = 1 / 20 := hw2_0
  have hW1 : W 0 i₁ = -1 / 20 := hw2_1
  rw [hW0, hW1, NumericalAnalysis.posPart_of_nonneg (by norm_num),
    NumericalAnalysis.negPart_of_nonneg (by norm_num),
    NumericalAnalysis.posPart_of_nonpos (by norm_num),
    NumericalAnalysis.negPart_of_nonpos (by norm_num)]
  have hcomb : ∀ u₀ u₁ v₀ v₁ : ℝ, |u₀| ≤ 4 → |v₁| ≤ 4 →
      |(1 / 20 : ℝ) * ((1 / 16 : ℝ) * u₀) + 0 * ((1 / 16 : ℝ) * u₁) +
        (0 * ((1 / 16 : ℝ) * v₀) + (-1 / 20 : ℝ) * ((1 / 16 : ℝ) * v₁))| ≤ 1 / 40 := by
    intro u₀ u₁ v₀ v₁ hu hv
    rw [zero_mul, zero_mul, add_zero, zero_add]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(1 / 20 : ℝ)| = 1 / 20 by norm_num,
      show |(-1 / 20 : ℝ)| = 1 / 20 by norm_num, show |(1 / 16 : ℝ)| = 1 / 16 by norm_num]
    nlinarith [hu, hv]
  exact ⟨hcomb _ _ _ _ h0.1 h1.2, hcomb _ _ _ _ h0.2 h1.1⟩

end

end Papers.arxiv_2305_10157
