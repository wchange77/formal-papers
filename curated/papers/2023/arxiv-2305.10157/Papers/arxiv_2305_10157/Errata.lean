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

public import Papers.arxiv_2305_10157.ActivationRelaxations
public import Papers.arxiv_2305_10157.InitialRelaxations
public import Papers.arxiv_2305_10157.SecondDerivBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Counterexamples and Repairs for Mathematical Errata in `arXiv:2305.10157v1`

Formalizes genuine-carrier counterexamples and verified repairs for every mathematical erratum
identified in `main.tex` under standard Lean axioms:

1. **Appendix B.3 (`main.tex:979`, Eq. 8 lower bias)**: prints `α^{(k)}_{2, j, n}` in
   `β^{(k)}_{4, j, n}` instead of `β^{(k)}_{2, j, n}`. Counterexample on a 3-layer `Real.tanh`
   `ANN` (`1 → 1 → 1 → 1`, layer `k = 1`, `x = ![1]`) where the literal `α₂` expression strictly
   exceeds `layerJacobian * firstDerivPost`, violating soundness, alongside the repaired bound.
2. **Appendix B.3 (`main.tex:996-997`, averaging denominator)**: `main.tex:996-997` divides by
   `d_{L-2}` (`dCur`) instead of `d_{L-3}` (`dPrev`), whereas the general recurrences at
   `main.tex:1021-1025` use `1 / d_{k-2}` (`1 / dPrev`). Counterexample on `HybridCoordBound`
   (`dPrev = 3, dCur = 2`) where `toLinearBound` scales incorrectly by `3 / 2`, alongside
   `HybridCoordBound.toLinearBound_stepBackwardAvg` proving exact equality with `1 / dPrev`.
3. **Appendix B.4 (`main.tex:1225`, `ν^{(k), U}_{1, j, n}`)**: prints `ι^{(k), U}_j` instead of
   `θ^{(k), U}_j` (`erratum_appB4_nuU1_counterexample`), alongside `layerMixedDerivBound_sound`.
   Also (`main.tex:1147-1148, 1271, 1299, 1329, 1357`), Theorem 2 prints a spurious
   `+ ψ^{(1), U/L}_{0, j, i}` (and `ρ^{(1), U/L}_{0, j, i}`) term even though
   `∂_{x_i^2} z^{(0)} = 0` (`erratum_appB4_thm2_psi0_counterexample`), alongside
   `secondDerivBound_sound`.
4. **Appendix C (`main.tex:1429, 1431, 1502, 1506, 1510, 1541`)**:
   - `erratum_appC_factored_convexComb_defect` and `erratum_appC_table2_r1r3_counterexample`:
     replacing `AffineFun.convexComb` by linear interpolation of `β_i` yields defect
     `α (1 - α) (s₁ - s₂) (β₁ - β₂)` and `0 < 1 = deriv Real.tanh 0` on `[-2, 2]`.
   - `erratum_appC_ymin_sign_counterexample` (`main.tex:1541`): refutes
     `y_min = argmin_{y ≤ 0} σ''(y)` (`σ'' ≥ 0` on `(-∞, 0]`, global minimum at `y₂ > 0`).
   - `erratum_appC_table2_r1r2_no_tangent_root` (`main.tex:1429`): refutes existence of a root
     `d₁ ∈ [y₁, u_b]` of `τ_{y₁, u_b}(σ', l_b, d₁) = 0` on `[-10, -1/2]`.
5. **Appendix D.1 & D.2 (`main.tex:1642, 1647`, Figure 8)**: swapped convexity of `-sin(πx)` on
   `[-1, 0]` vs `[0, 1]` (`not_convexOn_burgersInitFun_Icc_neg`,
   `not_concaveOn_burgersInitFun_Icc_pos`) and omitted minus sign in `(2 sech x)' = 2 sech x tanh x`
   (`erratum_appD2_sech_deriv_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

private def erratum1Layer : AffineLayer 1 1 where
  weight := Matrix.of ![![1]]; bias := ![0]

private def erratum1Box : IntervalBox 1 where
  lo := ![0]; hi := ![1]; le := fun i ↦ by fin_cases i; norm_num

private def erratum1DerivRel (l u : ℝ) :
    LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2) l u where
  lower := ⟨0, min (1 - Real.tanh l ^ 2) (1 - Real.tanh u ^ 2)⟩
  upper := ⟨0, 1⟩
  lower_le y hy := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]
    have hmono := StrictMono.monotone Real.tanh_strictMono
    have hsq : Real.tanh y ^ 2 ≤ max (Real.tanh l ^ 2) (Real.tanh u ^ 2) := by
      rcases le_total 0 (Real.tanh y) with hy0 | hy0
      · exact le_trans (by nlinarith [hmono hy.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hmono hy.1]) (le_max_left _ _)
    rcases le_max_iff.mp hsq with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  le_upper y _ := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]; linarith [sq_nonneg (Real.tanh y)]

private abbrev erratum1Chain : ANNChain 1 1 :=
  ANNChain.cons erratum1Layer (ANNChain.cons erratum1Layer (ANNChain.single erratum1Layer))

private abbrev erratum1ANN : ANN := ⟨1, 1, erratum1Chain⟩

/-- **Erratum 1 (Appendix B.3, `main.tex:979`)**: replacing `β^{(k)}_{2, j, n}` by
`α^{(k)}_{2, j, n}` in Eq. 8 breaks the lower bound on a genuine 3-layer `1 → 1 → 1 → 1`
`Real.tanh` network (`k = 1`, `x = ![1]`, `ζ = 0`, `η = 0`), whereas the repaired
`firstDerivLayerStepAt` holds. -/
theorem erratum_appB3_eq8_beta4_counterexample :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (ηk ζk : Fin (Φ.dimAt 2) → Fin (Φ.dimAt 1) → ℝ)
      (zBox : IntervalBox (Φ.dimAt 1)) (x : Fin Φ.inDim → ℝ)
      (j₂ : Fin (Φ.dimAt 2)) (j₁ : Fin (Φ.dimAt 1)) (i₀ : Fin Φ.inDim),
      B.mem x ∧ zBox.mem (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x) ∧
      (∀ j n, ηk j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j n, ζk j n ∈ Set.Icc (0 : ℝ) 1) ∧
      layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 1 x j₂ j₁ *
          firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x j₁ <
        (firstDerivLayerStepAt Φ B P rel1 1 ηk ζk zBox).beta0 j₂ j₁ *
            firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x j₁ +
          (firstDerivLayerStepAt Φ B P rel1 1 ηk ζk zBox).beta3 j₂ j₁ ⬝ᵥ x +
          (firstDerivBeta4 (zBox.lo j₁) (zBox.hi j₁)
            ((layerJacobianBox Φ B P rel1 1 j₂).lo j₁)
            ((layerJacobianBox Φ B P rel1 1 j₂).hi j₁) (ζk j₂ j₁)
            ((layerJacobianBound Φ P rel1 1 j₂).biasL j₁)
            ((layerJacobianBound Φ P rel1 1 j₂).biasU j₁) -
            firstDerivBeta2 (zBox.lo j₁) (zBox.hi j₁)
              ((layerJacobianBox Φ B P rel1 1 j₂).lo j₁)
              ((layerJacobianBox Φ B P rel1 1 j₂).hi j₁) (ζk j₂ j₁) +
            firstDerivAlpha2 (zBox.lo j₁) (zBox.hi j₁)
              ((layerJacobianBox Φ B P rel1 1 j₂).lo j₁)
              ((layerJacobianBox Φ B P rel1 1 j₂).hi j₁) (ηk j₂ j₁)) ∧
      (firstDerivLayerStepAt Φ B P rel1 1 ηk ζk zBox).IsSoundAt
        (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x) x
        (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 2 x) := by
  let Φ : ANN := erratum1ANN
  let P : PreActivationBounds Φ Real.tanh {x | erratum1Box.mem x} :=
    PreActivationBounds.ofCrownTanh Φ erratum1Box
  let rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ erratum1DerivRel ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let ηk : Fin (Φ.dimAt 2) → Fin (Φ.dimAt 1) → ℝ := fun _ _ ↦ 0
  let ζk : Fin (Φ.dimAt 2) → Fin (Φ.dimAt 1) → ℝ := fun _ _ ↦ 0
  let zBox : IntervalBox (Φ.dimAt 1) :=
    { lo := ![1 - Real.tanh 1 ^ 2]
      hi := ![1]
      le := fun n ↦ by
        rw [Fin.eq_zero n]
        have : 0 ≤ Real.tanh 1 ^ 2 := sq_nonneg _
        change 1 - Real.tanh 1 ^ 2 ≤ 1
        linarith }
  let x : Fin 1 → ℝ := ![1]
  let j₂ : Fin (Φ.dimAt 2) := ⟨0, by decide⟩
  let j₁ : Fin (Φ.dimAt 1) := ⟨0, by decide⟩
  let i₀ : Fin Φ.inDim := 0
  have hx : erratum1Box.mem x := fun i ↦ by fin_cases i; norm_num [erratum1Box, x]
  have hy0 : Φ.preAct Real.tanh 0 x j₁ = 1 := by
    rw [ANN.preAct_zero]; simp [Φ, erratum1ANN, erratum1Chain, erratum1Layer, x, j₁]
  have hy1 : Φ.preAct Real.tanh 1 x j₂ = Real.tanh 1 := by
    rw [ANN.preAct_mk, ANNChain.preAct_cons_succ, ANNChain.preAct_cons_zero]
    have h1 : erratum1Layer.eval ![1] 0 = 1 := by
      simp [erratum1Layer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    have h2 : multidimAct Real.tanh (erratum1Layer.eval ![1]) = ![Real.tanh 1] := by
      ext i; fin_cases i; simp only [multidimAct_apply, Matrix.cons_val_fin_one]
      change Real.tanh (erratum1Layer.eval ![1] 0) = Real.tanh 1; rw [h1]
    change erratum1Layer.eval (multidimAct Real.tanh (erratum1Layer.eval ![1])) 0 = Real.tanh 1
    rw [h2]; simp [erratum1Layer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hz1_val : firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x j₁ =
      1 - Real.tanh 1 ^ 2 := by
    rw [firstDerivPost_succ Φ Real.tanh _ i₀ (by decide : 1 < Φ.length) x,
      firstDerivPost_zero]
    have hmul0 : ((Φ.layerAt 0).weight *ᵥ (Pi.single i₀ (1 : ℝ) : Fin Φ.inDim → ℝ)) j₁ = 1 := by
      change (erratum1Layer.weight *ᵥ Pi.single i₀ (1 : ℝ)) 0 = 1
      simp [erratum1Layer, Matrix.mulVec, dotProduct, i₀]
    change (1 - Real.tanh (Φ.preAct Real.tanh 0 x j₁) ^ 2) *
      ((Φ.layerAt 0).weight *ᵥ (Pi.single i₀ (1 : ℝ) : Fin Φ.inDim → ℝ)) j₁ = _
    rw [hy0, hmul0, mul_one]
  have hj1_val : layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 1 x j₂ j₁ =
      1 - Real.tanh (Real.tanh 1) ^ 2 := by
    rw [layerJacobian_apply, hy1]
    simp [Φ, erratum1ANN, erratum1Chain, erratum1Layer, j₂, j₁]
  have hzBox : zBox.mem (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x) := by
    intro n; rw [Fin.eq_zero n]
    change 1 - Real.tanh 1 ^ 2 ≤
      firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x j₁ ∧
      firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 1 x j₁ ≤ 1
    rw [hz1_val]
    exact ⟨le_rfl, by linarith [sq_nonneg (Real.tanh 1)]⟩
  have hη : ∀ j n, ηk j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [ηk]
  have hζ : ∀ j n, ζk j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [ζk]
  have hstep := firstDerivLayerStepAt_sound Φ erratum1Box P rel1 1 (by decide : 1 + 1 < Φ.length)
    ηk ζk hη hζ i₀ zBox hx hzBox
  have hs0 : (rel1 1 j₂).lower.slope = 0 ∧ (rel1 1 j₂).upper.slope = 0 := ⟨rfl, rfl⟩
  have hjac_mat : (layerJacobianBound Φ P rel1 1 j₂).matL j₁ = 0 ∧
      (layerJacobianBound Φ P rel1 1 j₂).matU j₁ = 0 := by
    have hi0 : jacIota0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacIota0_def, hs0.1, hs0.2]
    have hl0 : jacLambda0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacLambda0_def, hs0.1, hs0.2]
    refine ⟨?_, ?_⟩
    · rw [layerJacobianBound_matL, jacLambda2_def, hl0,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp
    · rw [layerJacobianBound_matU, jacIota2_def, hi0,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
      simp
  have hw1 : (Φ.layerAt 1).weight j₂ j₁ = 1 := by
    simp [Φ, erratum1ANN, erratum1Chain, erratum1Layer, j₂, j₁]
  have hj_lo : (layerJacobianBox Φ erratum1Box P rel1 1 j₂).lo j₁ =
      min (1 - Real.tanh ((P.boxBounds 1).lo j₂) ^ 2)
        (1 - Real.tanh ((P.boxBounds 1).hi j₂) ^ 2) := by
    have hl0 : jacLambda0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacLambda0_def, hs0.1, hs0.2]
    rw [layerJacobianBox_def, AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def,
      hjac_mat.1, layerJacobianBound_biasL, jacLambda3_def, hl0,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp [jacLambda1_def, vecPos_def, vecNeg_def, hw1, rel1, erratum1DerivRel]
  have hj_hi : (layerJacobianBox Φ erratum1Box P rel1 1 j₂).hi j₁ = 1 := by
    have hi0 : jacIota0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacIota0_def, hs0.1, hs0.2]
    rw [layerJacobianBox_def, AffineVecBound.concretize_hi_eq erratum1Box _
        (layerJacobianBound_sound Φ P rel1 1 j₂) j₁,
      IntervalBox.affineBoxMax_def, hjac_mat.2, layerJacobianBound_biasU, jacIota3_def, hi0,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp [jacIota1_def, vecPos_def, vecNeg_def, hw1, rel1, erratum1DerivRel]
  have hjb_lo : (layerJacobianBound Φ P rel1 1 j₂).biasL j₁ =
      (layerJacobianBox Φ erratum1Box P rel1 1 j₂).lo j₁ := by
    have hl0 : jacLambda0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacLambda0_def, hs0.1, hs0.2]
    rw [hj_lo, layerJacobianBound_biasL, jacLambda3_def, hl0,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp [jacLambda1_def, hw1, rel1, erratum1DerivRel]
  have hjb_hi : (layerJacobianBound Φ P rel1 1 j₂).biasU j₁ = 1 := by
    have hi0 : jacIota0 Φ P rel1 1 j₂ j₁ = 0 := by
      simp [jacIota0_def, hs0.1, hs0.2]
    rw [layerJacobianBound_biasU, jacIota3_def, hi0,
      NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero]
    simp [jacIota1_def, hw1, rel1, erratum1DerivRel]
  have hstep_b3 : (firstDerivLayerStepAt Φ erratum1Box P rel1 1 ηk ζk zBox).beta3 j₂ j₁ = 0 := by
    rw [firstDerivLayerStepAt_beta3, firstDerivBeta3_def, hjac_mat.1, hjac_mat.2,
      smul_zero, smul_zero, add_zero]
  have hzL_pos : 0 < zBox.lo j₁ := by
    change 0 < 1 - Real.tanh 1 ^ 2; rw [Real.one_sub_tanh_sq]; positivity
  have hj_mem := layerJacobianBox_sound Φ erratum1Box P rel1 1 j₂ hx j₁
  rw [show (fun n ↦ layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 1 x j₂ n) j₁ =
      layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 1 x j₂ j₁ from rfl,
    hj1_val] at hj_mem
  have hj_lt_one : 1 - Real.tanh (Real.tanh 1) ^ 2 < 1 := by
    have ht1 : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
    have htt1 : 0 < Real.tanh (Real.tanh 1) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono ht1
    nlinarith
  have hstrict :
      (1 - Real.tanh (Real.tanh 1) ^ 2) * (1 - Real.tanh 1 ^ 2) <
        1 * (1 - Real.tanh 1 ^ 2) :=
    mul_lt_mul_of_pos_right hj_lt_one hzL_pos
  refine ⟨Φ, erratum1Box, P, rel1, ηk, ζk, zBox, x, j₂, j₁, i₀, hx, hzBox, hη, hζ, ?_, hstep⟩
  rw [firstDerivLayerStepAt_beta0, firstDerivBeta0_eq, hstep_b3, zero_dotProduct, add_zero,
    firstDerivBeta4_def, firstDerivBeta1_eq, firstDerivBeta2_eq, firstDerivAlpha2_eq,
    hz1_val, hj1_val, hj_hi, hjb_lo, hjb_hi]
  have hzlo : zBox.lo j₁ = 1 - Real.tanh 1 ^ 2 := rfl
  have hzhi : zBox.hi j₁ = 1 := rfl
  rw [hzlo, hzhi]
  dsimp [ηk, ζk]
  set jL := (layerJacobianBox Φ erratum1Box P rel1 1 j₂).lo j₁
  simp only [zero_mul, one_mul, mul_one, neg_zero, zero_add, sub_zero]
  rw [NumericalAnalysis.posPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    NumericalAnalysis.negPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  linarith

/-- **Erratum 2 (Appendix B.3, `main.tex:996-997`)**: `main.tex:996-997` divides distributed
`x`/bias updates by `d_{L-2}` (`dCur`) instead of `d_{L-3}` (`dPrev`), whereas the general
recurrences at `main.tex:1021-1025` use `1 / d_{k-2}` (`1 / dPrev`). Dividing by `dCur = 2`
instead of `dPrev = 3` inflates the collapsed affine bound by `3 / 2`, whereas
`HybridCoordBound.toLinearBound_stepBackwardAvg` proves exact equality using `1 / (dPrev : ℝ)`. -/
theorem erratum_appB3_avg_denominator_counterexample :
    ∃ (cb : HybridCoordBound 1 2 1) (s : HybridLayerStep 3 2 1),
      (∑ n : Fin 3, ∑ j : Fin 2,
        (NumericalAnalysis.posPart (cb.coeffU_L 0 j) * s.beta4 j n +
          NumericalAnalysis.negPart (cb.coeffU_L 0 j) * s.alpha4 j n +
          (1 / (2 : ℝ)) * cb.coeffBias_L 0 j)) ≠
        (cb.toLinearBound.stepBackward s).biasL 0 ∧
      (cb.stepBackwardAvg s).toLinearBound = cb.toLinearBound.stepBackward s := by
  let cb : HybridCoordBound 1 2 1 :=
    { coeffU_L := Matrix.of ![![1, 1]]
      coeffU_U := Matrix.of ![![1, 1]]
      coeffX_L := 0
      coeffX_U := 0
      coeffBias_L := fun _ _ ↦ 1
      coeffBias_U := fun _ _ ↦ 1 }
  let s : HybridLayerStep 3 2 1 :=
    { beta0 := 0, alpha0 := 0, beta3 := 0, alpha3 := 0, beta4 := 0, alpha4 := 0 }
  refine ⟨cb, s, ?_, cb.toLinearBound_stepBackwardAvg s (by decide : 0 < 3)⟩
  rw [HybridLinearBound.stepBackward_def]
  change (∑ n : Fin 3, ∑ j : Fin 2,
      (NumericalAnalysis.posPart (cb.coeffU_L 0 j) * s.beta4 j n +
        NumericalAnalysis.negPart (cb.coeffU_L 0 j) * s.alpha4 j n +
        (1 / (2 : ℝ)) * cb.coeffBias_L 0 j)) ≠
    cb.toLinearBound.biasL 0 +
      (matPos cb.toLinearBound.matU_L *ᵥ s.lowerBias) 0 +
      (matNeg cb.toLinearBound.matU_L *ᵥ s.upperBias) 0
  rw [HybridCoordBound.toLinearBound_biasL_apply]
  have hs_lb : s.lowerBias = 0 := by ext i; simp [HybridLayerStep.lowerBias_apply, s]
  have hs_ub : s.upperBias = 0 := by ext i; simp [HybridLayerStep.upperBias_apply, s]
  simp only [hs_lb, hs_ub, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
  simp only [cb, s, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  norm_num

private def erratum3Layer1 : AffineLayer 1 1 where
  weight := Matrix.of ![![5]]; bias := ![0]

private def erratum3Layer2 : AffineLayer 1 1 where
  weight := Matrix.of ![![1]]; bias := ![0]

private def erratum3Box : IntervalBox 1 where
  lo := ![-1]; hi := ![1]; le := fun i ↦ by fin_cases i; norm_num

private def erratum3SecondRel (l u : ℝ) :
    LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) l u where
  lower := ⟨0, -2⟩
  upper := ⟨0, 2⟩
  lower_le y _ := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]
    have h1 : -1 < Real.tanh y := Real.neg_one_lt_tanh y
    have h2 : Real.tanh y < 1 := Real.tanh_lt_one y
    have h3 : 0 ≤ 1 - Real.tanh y ^ 2 := by nlinarith
    have h4 : 1 - Real.tanh y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh y)]
    nlinarith
  le_upper y _ := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]
    have h1 : -1 < Real.tanh y := Real.neg_one_lt_tanh y
    have h2 : Real.tanh y < 1 := Real.tanh_lt_one y
    have h3 : 0 ≤ 1 - Real.tanh y ^ 2 := by nlinarith
    have h4 : 1 - Real.tanh y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh y)]
    nlinarith

private abbrev erratum3Chain : ANNChain 1 1 :=
  ANNChain.cons erratum3Layer1 (ANNChain.single erratum3Layer2)

private abbrev erratum3ANN : ANN := ⟨1, 1, erratum3Chain⟩

/-- **Erratum 3 (Appendix B.4, `main.tex:1225`)**: substituting `ι^{(k), U}_j` instead of
`θ^{(k), U}_j` into `ν^{(k), U}_{1, j}` strictly underestimates `layerMixedDeriv` on a genuine
2-layer `1 → 1 → 1` `Real.tanh` network (`W^{(1)} = [[5]]`, `x = ![-1/5]`, `ρ = 0`), whereas
`layerMixedDerivBound_sound` holds with `secondDerivNuU1`. -/
theorem erratum_appB4_nuU1_counterexample :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
      (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (ρk τk : Fin (Φ.dimAt 1) → ℝ) (x : Fin Φ.inDim → ℝ)
      (j₁ : Fin (Φ.dimAt 1)) (n₀ : Fin (Φ.dimAt 0)) (i₀ : Fin Φ.inDim),
      B.mem x ∧ (z1Bound 0).IsSoundOn
        (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0) {x | B.mem x} ∧
      (∀ j, ρk j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, τk j ∈ Set.Icc (0 : ℝ) 1) ∧
      (let θ := secondDerivWeightedFirstBox Φ z1Bound B 0
       let ι := secondDerivSigma2Box Φ B P rel2 0
       let w := (Φ.layerAt 0).weight j₁ n₀
       let nu0U := secondDerivNuU0 (θ.lo j₁) (θ.hi j₁) (ι.lo j₁) (ι.hi j₁) (ρk j₁)
       let nu1U_buggy := ρk j₁ * θ.lo j₁ + (1 - ρk j₁) * ι.hi j₁
       let nu2U := secondDerivNuU2 (θ.lo j₁) (θ.hi j₁) (ι.lo j₁) (ι.hi j₁) (ρk j₁)
       w * (nu0U * ((Φ.layerAt 0).weight *ᵥ
           firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0 x) j₁ +
         nu1U_buggy * (-2 * Real.tanh (Φ.preAct Real.tanh 0 x j₁) *
           (1 - Real.tanh (Φ.preAct Real.tanh 0 x j₁) ^ 2)) + nu2U) <
       layerMixedDeriv Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
         (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) i₀ 0 x j₁ n₀) ∧
      (layerMixedDerivBound Φ B P z1Bound rel2 0 ρk τk j₁).IsSoundOn
        (fun y n ↦ layerMixedDeriv Φ Real.tanh (fun z ↦ 1 - Real.tanh z ^ 2)
          (fun z ↦ -2 * Real.tanh z * (1 - Real.tanh z ^ 2)) i₀ 0 y j₁ n) {x | B.mem x} := by
  let Φ : ANN := erratum3ANN
  let P : PreActivationBounds Φ Real.tanh {x | erratum3Box.mem x} :=
    PreActivationBounds.ofCrownTanh Φ erratum3Box
  let z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim := fun k ↦
    if hk : k = 0 then
      { matL := 0, matU := 0
        biasL := fun n ↦ if n.1 = 0 then 1 else 0
        biasU := fun n ↦ if n.1 = 0 then 1 else 0 }
    else { matL := 0, matU := 0, biasL := 0, biasU := 0 }
  let rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ erratum3SecondRel ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let ρk : Fin (Φ.dimAt 1) → ℝ := fun _ ↦ 0
  let τk : Fin (Φ.dimAt 1) → ℝ := fun _ ↦ 0
  let x : Fin 1 → ℝ := ![-1 / 5]
  let j₁ : Fin (Φ.dimAt 1) := ⟨0, by decide⟩
  let n₀ : Fin (Φ.dimAt 0) := ⟨0, by decide⟩
  let i₀ : Fin Φ.inDim := 0
  have hx : erratum3Box.mem x := fun i ↦ by fin_cases i; norm_num [erratum3Box, x]
  have hz1 : (z1Bound 0).IsSoundOn
      (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0)
      {y | erratum3Box.mem y} := fun y _ n ↦ by
    have hn : n = n₀ := by rw [Fin.eq_zero n]; rfl
    subst hn
    rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, firstDerivPost_zero]
    have hml : (z1Bound 0).matL n₀ = 0 := rfl
    have hmu : (z1Bound 0).matU n₀ = 0 := rfl
    have hbl : (z1Bound 0).biasL n₀ = 1 := rfl
    have hbu : (z1Bound 0).biasU n₀ = 1 := rfl
    have hpi : (Pi.single i₀ (1 : ℝ) : Fin Φ.inDim → ℝ) n₀ = 1 := rfl
    rw [hml, hmu, hbl, hbu, hpi, zero_dotProduct, zero_add]
    exact ⟨le_rfl, le_rfl⟩
  have hρ : ∀ j, ρk j ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [ρk]
  have hτ : ∀ j, τk j ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num [τk]
  have hw0 : (Φ.layerAt 0).weight j₁ n₀ = 5 := by
    simp [Φ, erratum3ANN, erratum3Chain, erratum3Layer1, j₁, n₀]
  have hE_mat : (secondDerivWeightedFirstBound Φ z1Bound 0).matL j₁ = 0 ∧
      (secondDerivWeightedFirstBound Φ z1Bound 0).matU j₁ = 0 := by
    refine ⟨?_, ?_⟩
    · rw [secondDerivWeightedFirstBound_matL]
      have hz0 : (z1Bound 0).matL = 0 ∧ (z1Bound 0).matU = 0 := by simp [z1Bound]
      rw [hz0.1, hz0.2, Matrix.mul_zero, Matrix.mul_zero, add_zero]; rfl
    · rw [secondDerivWeightedFirstBound_matU]
      have hz0 : (z1Bound 0).matL = 0 ∧ (z1Bound 0).matU = 0 := by simp [z1Bound]
      rw [hz0.1, hz0.2, Matrix.mul_zero, Matrix.mul_zero, add_zero]; rfl
  have hE_bias : (secondDerivWeightedFirstBound Φ z1Bound 0).biasL j₁ = 5 ∧
      (secondDerivWeightedFirstBound Φ z1Bound 0).biasU j₁ = 5 := by
    have hz0 : (z1Bound 0).biasL n₀ = 1 ∧ (z1Bound 0).biasU n₀ = 1 := ⟨rfl, rfl⟩
    rw [secondDerivWeightedFirstBound_biasL, secondDerivWeightedFirstBound_biasU]
    have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f n₀ := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr (by decide : 1 = Φ.dimAt 0)) f, Fin.sum_univ_one]; rfl
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hsum0, matPos_apply,
      matNeg_apply, hw0, hz0.1, hz0.2]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hθ : (secondDerivWeightedFirstBox Φ z1Bound erratum3Box 0).lo j₁ = 5 ∧
      (secondDerivWeightedFirstBox Φ z1Bound erratum3Box 0).hi j₁ = 5 := by
    rw [secondDerivWeightedFirstBox_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq erratum3Box _
        (secondDerivWeightedFirstBound_sound Φ z1Bound hz1) j₁,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
      hE_mat.1, hE_mat.2, hE_bias.1, hE_bias.2, vecPos_def, vecNeg_def]
    simp [dotProduct]
  have hι : (secondDerivSigma2Box Φ erratum3Box P rel2 0).lo j₁ = -2 ∧
      (secondDerivSigma2Box Φ erratum3Box P rel2 0).hi j₁ = 2 := by
    have hH_mat : ∀ r, (secondDerivSigma2Bound Φ P rel2 0).matL j₁ r = 0 ∧
        (secondDerivSigma2Bound Φ P rel2 0).matU j₁ r = 0 := fun r ↦ by
      have hs : (rel2 0 j₁).lower.slope = 0 ∧ (rel2 0 j₁).upper.slope = 0 := ⟨rfl, rfl⟩
      rw [secondDerivSigma2Bound_matL_apply, secondDerivSigma2Bound_matU_apply, hs.1, hs.2]
      simp
    have hH_bias : (secondDerivSigma2Bound Φ P rel2 0).biasL j₁ = -2 ∧
        (secondDerivSigma2Bound Φ P rel2 0).biasU j₁ = 2 := by
      have hs : (rel2 0 j₁).lower.slope = 0 ∧ (rel2 0 j₁).upper.slope = 0 := ⟨rfl, rfl⟩
      have hi : (rel2 0 j₁).lower.intercept = -2 ∧ (rel2 0 j₁).upper.intercept = 2 := ⟨rfl, rfl⟩
      rw [secondDerivSigma2Bound_biasL_apply, secondDerivSigma2Bound_biasU_apply,
        hs.1, hs.2, hi.1, hi.2]
      simp
    rw [secondDerivSigma2Box_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq erratum3Box _ (secondDerivSigma2Bound_sound Φ P rel2 0) j₁,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def]
    simp only [(hH_mat _).1, (hH_mat _).2, hH_bias.1, hH_bias.2,
      vecPos_def, vecNeg_def, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
      dotProduct, zero_mul, Finset.sum_const_zero, add_zero, zero_add, and_self]
  have hpre : Φ.preAct Real.tanh 0 x j₁ = -1 := by
    rw [ANN.preAct_zero]; simp [Φ, erratum3ANN, erratum3Chain, erratum3Layer1, x, j₁]
  have hwf : ((Φ.layerAt 0).weight *ᵥ
      firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0 x) j₁ = 5 := by
    rw [firstDerivPost_zero]
    have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f n₀ := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr (by decide : 1 = Φ.dimAt 0)) f, Fin.sum_univ_one]; rfl
    change ∑ r : Fin (Φ.dimAt 0),
      (Φ.layerAt 0).weight j₁ r * (Pi.single i₀ (1 : ℝ) : Fin Φ.inDim → ℝ) r = 5
    rw [hsum0]
    have hpi : (Pi.single i₀ (1 : ℝ) : Fin Φ.inDim → ℝ) n₀ = 1 := rfl
    rw [hw0, hpi, mul_one]
  refine ⟨Φ, erratum3Box, P, z1Bound, rel2, ρk, τk, x, j₁, n₀, i₀,
    hx, hz1, hρ, hτ, ?_,
    layerMixedDerivBound_sound Φ erratum3Box P z1Bound rel2 0 ρk τk j₁ i₀ hz1 (hρ j₁) (hτ j₁)⟩
  dsimp only
  rw [layerMixedDeriv_apply, secondDerivNuU0_eq, secondDerivNuU2_eq,
    hθ.1, hθ.2, hι.1, hι.2, hpre, hwf, hw0, Real.tanh_neg]
  dsimp [ρk]
  have ht1 : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  have hs1 : 0 < 1 - Real.tanh 1 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  have hprod : 0 < Real.tanh 1 * (1 - Real.tanh 1 ^ 2) := mul_pos ht1 hs1
  nlinarith

private def erratum2Box : IntervalBox 1 where
  lo := ![-1 / 10]; hi := ![1 / 10]; le := fun i ↦ by fin_cases i; norm_num

private abbrev erratum2Chain : ANNChain 1 1 :=
  ANNChain.cons erratum1Layer (ANNChain.single erratum1Layer)

private abbrev erratum2ANN : ANN := ⟨1, 1, erratum2Chain⟩

private lemma tanh_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun s ↦ 1 - Real.tanh s ^ 2)
      hpos Real.continuous_tanh.continuousOn (fun s _ ↦ hasDerivAt_tanh_one_sub_sq s)
    rw [Real.tanh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
    have h1 : 1 - Real.tanh c ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh c)]
    nlinarith

private lemma tanh_second_bound_tenth {y : ℝ} (hy1 : -1 / 10 ≤ y) (hy2 : y ≤ 1 / 10) :
    -1 / 5 ≤ -2 * Real.tanh y * (1 - Real.tanh y ^ 2) ∧
      -2 * Real.tanh y * (1 - Real.tanh y ^ 2) ≤ 1 / 5 := by
  have h1 : -1 / 10 ≤ Real.tanh y ∧ Real.tanh y ≤ 1 / 10 := by
    rcases le_total 0 y with hy | hy
    · exact ⟨by linarith [Real.tanh_nonneg hy], le_trans (tanh_le_of_nonneg hy) hy2⟩
    · have hle : Real.tanh (-y) ≤ -y := tanh_le_of_nonneg (neg_nonneg.mpr hy)
      have hnn : 0 ≤ Real.tanh (-y) := Real.tanh_nonneg (neg_nonneg.mpr hy)
      rw [Real.tanh_neg] at hle hnn
      exact ⟨by linarith, by linarith⟩
  have h2 : 0 ≤ 1 - Real.tanh y ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  have h3 : 1 - Real.tanh y ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh y)]
  exact ⟨by nlinarith, by nlinarith⟩

private def erratum2SecondRel (l u : ℝ) :
    LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) l u :=
  if h : -1 / 10 ≤ l ∧ u ≤ 1 / 10 then
    { lower := ⟨0, -1 / 5⟩, upper := ⟨0, 1 / 5⟩
      lower_le := fun _ hy ↦ by
        rw [AffineFun.eval_mk, zero_mul, zero_add]
        exact (tanh_second_bound_tenth (le_trans h.1 hy.1) (le_trans hy.2 h.2)).1
      le_upper := fun _ hy ↦ by
        rw [AffineFun.eval_mk, zero_mul, zero_add]
        exact (tanh_second_bound_tenth (le_trans h.1 hy.1) (le_trans hy.2 h.2)).2 }
  else erratum3SecondRel l u

private lemma concretize_const_eq {m n : ℕ} (B : IntervalBox n) (Ab : AffineVecBound m n)
    {f : (Fin n → ℝ) → Fin m → ℝ} (hs : Ab.IsSoundOn f {y | B.mem y}) (j : Fin m)
    {cL cU : ℝ} (hmL : Ab.matL j = 0) (hmU : Ab.matU j = 0)
    (hbL : Ab.biasL j = cL) (hbU : Ab.biasU j = cU) :
    (Ab.concretize B).lo j = cL ∧ (Ab.concretize B).hi j = cU := by
  rw [AffineVecBound.concretize_lo, AffineVecBound.concretize_hi_eq B Ab hs j,
    IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def, hmL, hmU, hbL, hbU,
    vecPos_def, vecNeg_def]
  simp [dotProduct]

/-- **Erratum 3b (Appendix B.4, `main.tex:1147-1148, 1271, 1299, 1329, 1357`)**: Theorem 2
prints a spurious `+ ψ^{(1), U/L}_{0, j, i}` (and `ρ^{(1), U/L}_{0, j, i}`) term matching
Theorem 1's `∂_{x_i} z^{(0)} = e_i`, even though Lemma 2 has `∂_{x_i^2} z^{(0)} = 0`. On a
2-layer `1 → 1 → 1` `Real.tanh` network (`W^{(1)} = [[1]]`, `W^{(2)} = [[1]]`,
`B = [-1/10, 1/10]`, `x = ![0]`), the literal `main.tex:1148` lower bound evaluates to
`4 / 5 > 0 = ∂_{x^2} u_θ(0)`, whereas the repaired `secondDerivBound` is sound. -/
theorem erratum_appB4_thm2_psi0_counterexample :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim)
      (jacBound : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → AffineVecBound (Φ.dimAt k) Φ.inDim)
      (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (η γ ζ δ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
      (ρ τ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
      (x : Fin Φ.inDim → ℝ) (i₀ : Fin Φ.inDim) (j₀ : Fin Φ.outDim),
      B.mem x ∧
      (∀ k < Φ.length, (z1Bound k).IsSoundOn
        (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ k) {y | B.mem y}) ∧
      (∀ k, k + 1 < Φ.length → ∀ j, (jacBound k j).IsSoundOn
        (fun y n ↦ layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) k y j n)
        {y | B.mem y}) ∧
      (∀ k j n, η k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, γ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, ζ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, δ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j, ρ k j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j, τ k j ∈ Set.Icc (0 : ℝ) 1) ∧
      (let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
        (secondDerivLayerStep Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ)
        (outputWeightMatrix Φ)
       partialDeriv2 i₀ (Φ.realize Real.tanh) x j₀ <
         cb.coeffU_L j₀ i₀ +
           ∑ r : Fin (Φ.dimAt 0), (cb.coeffX_L j₀ r ⬝ᵥ x + cb.coeffBias_L j₀ r)) ∧
      (secondDerivBound Φ B P z1Bound jacBound rel2 η γ ζ δ ρ τ).IsSoundOn
        (partialDeriv2 i₀ (Φ.realize Real.tanh)) {y | B.mem y} := by
  let Φ : ANN := erratum2ANN
  let P : PreActivationBounds Φ Real.tanh {x | erratum2Box.mem x} :=
    PreActivationBounds.ofCrownTanh Φ erratum2Box
  let rel1 := fun k j ↦ erratum1DerivRel ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let z1Bound : ∀ k : ℕ, AffineVecBound (Φ.dimAt k) Φ.inDim := fun k ↦
    if k = 0 then { matL := 0, matU := 0, biasL := fun _ ↦ 1, biasU := fun _ ↦ 1 }
    else { matL := 0, matU := 0, biasL := fun _ ↦ 0, biasU := fun _ ↦ 1 }
  let jacBound := layerJacobianBound Φ P rel1
  let rel2 := fun k j ↦ erratum2SecondRel ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let w0 : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 0
  let w1 : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ := fun _ _ ↦ 0
  let x : Fin Φ.inDim → ℝ := ![0]
  let i₀ : Fin Φ.inDim := 0
  let j₀ : Fin Φ.outDim := 0
  let j₁ : Fin (Φ.dimAt 1) := ⟨0, by decide⟩
  let n₀ : Fin (Φ.dimAt 0) := ⟨0, by decide⟩
  have hx : erratum2Box.mem x := fun i ↦ by fin_cases i; norm_num [erratum2Box, x]
  have hw0 : (Φ.layerAt 0).weight j₁ n₀ = 1 := by
    simp [Φ, erratum2ANN, erratum2Chain, erratum1Layer, j₁, n₀]
  have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f n₀ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr (by decide : 1 = Φ.dimAt 0)) f, Fin.sum_univ_one]; rfl
  have hsum1 : ∀ f : Fin (Φ.dimAt 1) → ℝ, (∑ j, f j) = f j₁ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr (by decide : 1 = Φ.dimAt 1)) f, Fin.sum_univ_one]; rfl
  have hz1 : ∀ k < Φ.length, (z1Bound k).IsSoundOn
      (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ k)
      {y | erratum2Box.mem y} := by
    intro k hk y _ n
    have hlen : Φ.length = 2 := rfl
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hn : n = n₀ := Fin.ext (by have h : (n : ℕ) < 1 := n.isLt; change (n : ℕ) = 0; omega)
      rw [hn, AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
        show firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0 y n₀ = 1 by
          rw [firstDerivPost_zero]; rfl]
      rw [show (z1Bound 0).matL n₀ = 0 from rfl, show (z1Bound 0).matU n₀ = 0 from rfl,
        show (z1Bound 0).biasL n₀ = 1 from rfl, show (z1Bound 0).biasU n₀ = 1 from rfl,
        zero_dotProduct]
      norm_num
    · have hn : n = j₁ := Fin.ext (by have h : (n : ℕ) < 1 := n.isLt; change (n : ℕ) = 0; omega)
      rw [hn, AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply,
        firstDerivPost_succ Φ Real.tanh _ i₀ (by decide : 1 < Φ.length) y]
      have hmul0 :
          ((Φ.layerAt 0).weight *ᵥ
            firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) i₀ 0 y) j₁ = 1 := by
        rw [Matrix.mulVec, dotProduct, hsum0, hw0, one_mul, firstDerivPost_zero]; rfl
      dsimp only
      rw [show (z1Bound 1).matL j₁ = 0 from rfl, show (z1Bound 1).matU j₁ = 0 from rfl,
        show (z1Bound 1).biasL j₁ = 0 from rfl, show (z1Bound 1).biasU j₁ = 1 from rfl,
        hmul0, zero_dotProduct, zero_add, mul_one]
      exact ⟨by rw [Real.one_sub_tanh_sq]; positivity,
        by linarith [sq_nonneg (Real.tanh (Φ.preAct Real.tanh 0 y j₁))]⟩
  have hjac : ∀ k, k + 1 < Φ.length → ∀ j, (jacBound k j).IsSoundOn
      (fun y n ↦ layerJacobian Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) k y j n)
      {y | erratum2Box.mem y} := fun k _ j ↦ layerJacobianBound_sound Φ P rel1 k j
  have hw0_cc : ∀ k j n, w0 k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [w0]
  have hw1_cc : ∀ k j, w1 k j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [w1]
  have hsound := secondDerivBound_sound Φ erratum2Box P z1Bound jacBound rel2
    w0 w0 w0 w0 w1 w1 hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh
    hw0_cc hw0_cc hw0_cc hw0_cc hw1_cc hw1_cc i₀ hz1 hjac
  have hpos1 := NumericalAnalysis.posPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have hneg1 := NumericalAnalysis.negPart_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have hp0_bounds : (P.boxBounds 0).lo j₁ = -1 / 10 ∧ (P.boxBounds 0).hi j₁ = 1 / 10 := by
    have hp0 : P.boxBounds 0 =
        ((AffineVecBound.id 1).affineStep erratum1Layer).concretize erratum2Box := by
      rw [PreActivationBounds.ofCrownTanh_boxBounds, crownPreActBox_zero]; rfl
    have hAb : ((AffineVecBound.id 1).affineStep erratum1Layer).IsSoundOn
        erratum1Layer.eval {y | erratum2Box.mem y} :=
      AffineVecBound.affineStep_soundOn (AffineVecBound.id 1) erratum1Layer
        (fun _ _ ↦ Set.mem_univ _) (AffineVecBound.id_soundOn Set.univ)
    refine ⟨?_, ?_⟩
    · rw [show (P.boxBounds 0).lo j₁ =
          (((AffineVecBound.id 1).affineStep erratum1Layer).concretize erratum2Box).lo 0 by
          rw [hp0]; rfl,
        AffineVecBound.concretize_lo, IntervalBox.affineBoxMin_def,
        AffineVecBound.affineStep_matL, AffineVecBound.affineStep_biasL,
        AffineVecBound.id_matL, AffineVecBound.id_biasL,
        Matrix.one_mul, Matrix.one_mulVec, add_zero]
      simp [dotProduct, erratum1Layer, erratum2Box]
    · rw [show (P.boxBounds 0).hi j₁ =
          (((AffineVecBound.id 1).affineStep erratum1Layer).concretize erratum2Box).hi 0 by
          rw [hp0]; rfl,
        AffineVecBound.concretize_hi_eq erratum2Box _ hAb 0, IntervalBox.affineBoxMax_def,
        AffineVecBound.affineStep_matU, AffineVecBound.affineStep_biasU,
        AffineVecBound.id_matU, AffineVecBound.id_biasU,
        Matrix.one_mul, Matrix.one_mulVec, add_zero]
      simp [dotProduct, erratum1Layer, erratum2Box]
  have hrel2_0 : (rel2 0 j₁).lower.slope = 0 ∧ (rel2 0 j₁).upper.slope = 0 ∧
      (rel2 0 j₁).lower.intercept = -1 / 5 ∧ (rel2 0 j₁).upper.intercept = 1 / 5 := by
    dsimp [rel2, erratum2SecondRel]
    rw [hp0_bounds.1, hp0_bounds.2]
    split_ifs with h
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exfalso; exact h (by norm_num)
  have hout_w : outputWeightMatrix Φ j₀ ⟨0, by decide⟩ = 1 := by
    rw [outputWeightMatrix_apply]; simp [Φ, erratum2ANN, erratum2Chain, erratum1Layer, j₀]
  have hz1_box : ((z1Bound 0).concretize erratum2Box).lo n₀ = 1 ∧
      ((z1Bound 0).concretize erratum2Box).hi n₀ = 1 :=
    concretize_const_eq erratum2Box (z1Bound 0) (hz1 0 (by decide)) n₀ rfl rfl rfl rfl
  have hE : (secondDerivWeightedFirstBound Φ z1Bound 0).matL j₁ = 0 ∧
      (secondDerivWeightedFirstBound Φ z1Bound 0).matU j₁ = 0 ∧
      (secondDerivWeightedFirstBound Φ z1Bound 0).biasL j₁ = 1 ∧
      (secondDerivWeightedFirstBound Φ z1Bound 0).biasU j₁ = 1 := by
    have hz0 : (z1Bound 0).matL = 0 ∧ (z1Bound 0).matU = 0 := ⟨rfl, rfl⟩
    have hzb : (z1Bound 0).biasL n₀ = 1 ∧ (z1Bound 0).biasU n₀ = 1 := ⟨rfl, rfl⟩
    refine ⟨by rw [secondDerivWeightedFirstBound_matL, hz0.1, hz0.2]; simp; rfl,
      by rw [secondDerivWeightedFirstBound_matU, hz0.1, hz0.2]; simp; rfl, ?_, ?_⟩
    · rw [secondDerivWeightedFirstBound_biasL]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hsum0, matPos_apply, matNeg_apply,
        hw0, hzb.1, hzb.2]; norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
    · rw [secondDerivWeightedFirstBound_biasU]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hsum0, matPos_apply, matNeg_apply,
        hw0, hzb.1, hzb.2]; norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hθ : (secondDerivWeightedFirstBox Φ z1Bound erratum2Box 0).lo j₁ = 1 ∧
      (secondDerivWeightedFirstBox Φ z1Bound erratum2Box 0).hi j₁ = 1 := by
    rw [secondDerivWeightedFirstBox_def]
    exact concretize_const_eq erratum2Box _
      (secondDerivWeightedFirstBound_sound Φ z1Bound (hz1 0 (by decide)))
      j₁ hE.1 hE.2.1 hE.2.2.1 hE.2.2.2
  have hH : (secondDerivSigma2Bound Φ P rel2 0).matL j₁ = 0 ∧
      (secondDerivSigma2Bound Φ P rel2 0).matU j₁ = 0 ∧
      (secondDerivSigma2Bound Φ P rel2 0).biasL j₁ = -1 / 5 ∧
      (secondDerivSigma2Bound Φ P rel2 0).biasU j₁ = 1 / 5 :=
    ⟨funext fun _ ↦ by rw [secondDerivSigma2Bound_matL_apply, hrel2_0.1]; simp,
     funext fun _ ↦ by rw [secondDerivSigma2Bound_matU_apply, hrel2_0.2.1]; simp,
     by rw [secondDerivSigma2Bound_biasL_apply, hrel2_0.1, hrel2_0.2.2.1]; simp,
     by rw [secondDerivSigma2Bound_biasU_apply, hrel2_0.2.1, hrel2_0.2.2.2]; simp⟩
  have hι : (secondDerivSigma2Box Φ erratum2Box P rel2 0).lo j₁ = -1 / 5 ∧
      (secondDerivSigma2Box Φ erratum2Box P rel2 0).hi j₁ = 1 / 5 := by
    rw [secondDerivSigma2Box_def]
    exact concretize_const_eq erratum2Box _ (secondDerivSigma2Bound_sound Φ P rel2 0)
      j₁ hH.1 hH.2.1 hH.2.2.1 hH.2.2.2
  let mBound := layerMixedDerivBound Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁
  let mBox := mBound.concretize erratum2Box
  have hmix :
      (mixedUp0 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = -1 / 5 ∧
        mixedUp1 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = 1 ∧
        mixedUp2 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = 1 / 5) ∧
      (mixedLo0 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = 1 / 5 ∧
        mixedLo1 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = 1 ∧
        mixedLo2 Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ n₀ = -1 / 5) := by
    rw [mixedUp0_def, mixedUp1_def, mixedUp2_def, mixedLo0_def, mixedLo1_def, mixedLo2_def,
      secondDerivUpsilonU_def, secondDerivUpsilonU_def, secondDerivUpsilonU_def,
      secondDerivUpsilonL_def, secondDerivUpsilonL_def, secondDerivUpsilonL_def,
      hθ.1, hθ.2, hι.1, hι.2, hw0, secondDerivNuU0_eq, secondDerivNuU1_eq, secondDerivNuU2_eq,
      secondDerivNuL0_eq, secondDerivNuL1_eq, secondDerivNuL2_eq]
    dsimp [w1]; norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hm_mat : mBound.matL n₀ = 0 ∧ mBound.matU n₀ = 0 :=
    ⟨by dsimp only [mBound]; rw [layerMixedDerivBound_matL, hE.1, hE.2.1, hH.1, hH.2.1]; simp,
     by dsimp only [mBound]; rw [layerMixedDerivBound_matU, hE.1, hE.2.1, hH.1, hH.2.1]; simp⟩
  have hm_bias : mBound.biasL n₀ = -1 / 5 ∧ mBound.biasU n₀ = 1 / 5 := by
    dsimp only [mBound]
    rw [layerMixedDerivBound_biasL, layerMixedDerivBound_biasU, hE.2.2.1, hE.2.2.2, hH.2.2.1,
      hH.2.2.2, hmix.2.1, hmix.2.2.1, hmix.2.2.2, hmix.1.1, hmix.1.2.1, hmix.1.2.2]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hm_box : mBox.lo n₀ = -1 / 5 ∧ mBox.hi n₀ = 1 / 5 :=
    concretize_const_eq erratum2Box mBound
      (layerMixedDerivBound_sound Φ erratum2Box P z1Bound rel2 0 (w1 0) (w1 0) j₁ i₀
        (hz1 0 (by decide)) (hw1_cc 0 j₁) (hw1_cc 0 j₁)) n₀
      hm_mat.1 hm_mat.2 hm_bias.1 hm_bias.2
  have hj_hi : ((jacBound 0 j₁).concretize erratum2Box).hi n₀ = 1 := by
    have hi0 : jacIota0 Φ P rel1 0 j₁ n₀ = 0 := by
      simp [jacIota0_def, show (rel1 0 j₁).lower.slope = 0 from rfl,
        show (rel1 0 j₁).upper.slope = 0 from rfl]
    rw [AffineVecBound.concretize_hi_eq erratum2Box _ (hjac 0 (by decide) j₁) n₀,
      IntervalBox.affineBoxMax_def, show (jacBound 0 j₁).matU n₀ = 0 from by
        change (layerJacobianBound Φ P rel1 0 j₁).matU n₀ = 0
        rw [layerJacobianBound_matU, jacIota2_def, hi0]; simp,
      show (jacBound 0 j₁).biasU n₀ = 1 from by
        change (layerJacobianBound Φ P rel1 0 j₁).biasU n₀ = 1
        rw [layerJacobianBound_biasU, jacIota3_def, hi0]; simp [jacIota1_def, hw0, rel1,
          erratum1DerivRel], vecPos_def, vecNeg_def]; simp [dotProduct]
  let step0 := secondDerivLayerStep Φ erratum2Box P z1Bound jacBound rel2 w0 w0 w0 w0 w1 w1 0
  have hstep : step0.beta0 j₁ n₀ = 1 ∧ step0.beta4 j₁ n₀ = -1 / 5 := by
    dsimp only [step0]
    refine ⟨?_, ?_⟩
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta0, secondDerivBeta2_eq, hj_hi]
      dsimp [w0]; ring
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta4, secondDerivBeta6_def,
        secondDerivBeta0_eq, secondDerivBeta1_eq, secondDerivBeta3_eq, secondDerivBeta4_eq,
        secondDerivHiddenBox_zero_lo, secondDerivHiddenBox_zero_hi, hz1_box.1, hz1_box.2]
      dsimp only [mBox, mBound] at hm_box hm_bias
      rw [hm_box.1, hm_box.2, hm_bias.1, hm_bias.2,
        show (z1Bound 0).biasL n₀ = 1 from rfl, show (z1Bound 0).biasU n₀ = 1 from rfl]
      dsimp [w0]; norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hx0 : x = 0 := by ext i; fin_cases i; rfl
  have hpd2 : partialDeriv2 i₀ (Φ.realize Real.tanh) x j₀ = 0 := by
    rw [partialDeriv2_realize_eq' Φ hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh i₀ x,
      secondDerivOut_def, castVec_apply]
    change ((Φ.layerAt 1).weight *ᵥ
      secondDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
        (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) i₀ 1 x) ⟨0, by decide⟩ = 0
    rw [Matrix.mulVec, dotProduct, hsum1]
    have hw1_0 : (Φ.layerAt 1).weight ⟨0, by decide⟩ j₁ = 1 := by
      simp [Φ, erratum2ANN, erratum2Chain, erratum1Layer, j₁]
    have hpre0 : Φ.preAct Real.tanh 0 x j₁ = 0 := by
      rw [ANN.preAct_zero, hx0]
      change (erratum1Layer.eval 0) 0 = 0
      simp [erratum1Layer, AffineLayer.eval_apply, Matrix.mulVec_zero]
    rw [hw1_0, one_mul, secondDerivPost_succ Φ Real.tanh _ _ i₀ (by decide) x,
      secondDerivPost_zero]
    dsimp only
    rw [hpre0, Real.tanh_zero, Matrix.mulVec_zero, Pi.zero_apply]
    ring
  let Wout : Matrix (Fin Φ.outDim) (Fin (Φ.dimAt 1)) ℝ := outputWeightMatrix Φ
  have hWout : Wout j₀ j₁ = 1 := hout_w
  let cb := hybridBackpropReadoutAvg (Φ.length - 1) Φ.dimAt
    (secondDerivLayerStep Φ erratum2Box P z1Bound jacBound rel2 w0 w0 w0 w0 w1 w1)
    (outputWeightMatrix Φ)
  have hcb_eq : cb = (HybridCoordBound.ofReadout Wout).stepBackwardAvg step0 := by
    change hybridBackpropReadoutAvg 1 Φ.dimAt _ Wout = _
    rw [hybridBackpropReadoutAvg_def, hybridBackpropAvg_succ, hybridBackpropAvg_zero]
  have hcb_u : cb.coeffU_L j₀ i₀ = 1 := by
    change cb.coeffU_L j₀ n₀ = 1
    rw [hcb_eq, HybridCoordBound.stepBackwardAvg_coeffU_L, hsum1,
      HybridCoordBound.ofReadout_coeffU_L, hWout, hpos1, hneg1, one_mul, zero_mul, add_zero]
    exact hstep.1
  have hcb_b :
      (∑ r : Fin (Φ.dimAt 0), (cb.coeffX_L j₀ r ⬝ᵥ x + cb.coeffBias_L j₀ r)) = -1 / 5 := by
    rw [hsum0, hx0, dotProduct_zero, zero_add, hcb_eq,
      HybridCoordBound.stepBackwardAvg_coeffBias_L, hsum1, HybridCoordBound.ofReadout_coeffU_L,
      HybridCoordBound.ofReadout_coeffBias_L, hWout, hpos1, hneg1, one_mul, zero_mul,
      Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero, add_zero]
    exact hstep.2
  refine ⟨Φ, erratum2Box, P, z1Bound, jacBound, rel2, w0, w0, w0, w0, w1, w1, x, i₀, j₀,
    hx, hz1, hjac, hw0_cc, hw0_cc, hw0_cc, hw0_cc, hw1_cc, hw1_cc, ?_, hsound⟩
  dsimp only at hcb_u hcb_b ⊢; rw [hpd2, hcb_u, hcb_b]; norm_num

/-- **Erratum 4a (Appendix C algebraic identity)**: replacing `AffineFun.convexComb` with linear
interpolation of factored shifts `factoredAffineFun (α s₁ + (1 - α) s₂) (α β₁ + (1 - α) β₂)`
introduces the discrepancy `α (1 - α) (s₁ - s₂) (β₁ - β₂)`. -/
theorem erratum_appC_factored_convexComb_defect (α s₁ β₁ s₂ β₂ y : ℝ) :
    (AffineFun.convexComb (1 - α) (factoredAffineFun s₁ β₁) (factoredAffineFun s₂ β₂)).eval y -
        (factoredAffineFun (α * s₁ + (1 - α) * s₂) (α * β₁ + (1 - α) * β₂)).eval y =
      α * (1 - α) * (s₁ - s₂) * (β₁ - β₂) := by
  rw [AffineFun.eval_convexComb, factoredAffineFun_eval, factoredAffineFun_eval,
    factoredAffineFun_eval]
  ring

private lemma five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith

private lemma tanhDerivInflectPos_lt_one_erratum : tanhDerivInflectPos < 1 := by
  have hexp := five_halves_le_exp_one
  have hinv_eq : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'
  have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hth : (2 / 3 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      lt_div_iff₀ (by positivity : 0 < (Real.exp 1 + (Real.exp 1)⁻¹) / 2)]
    nlinarith
  have hs : 3 / 2 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      3 / 2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt : (1 / Real.sqrt 3 : ℝ) < 2 / 3 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  exact (Real.tanh_strictMono.lt_iff_lt).mp (by rw [tanh_tanhDerivInflectPos]; linarith)

/-- **Erratum 4b (Appendix C, Table 2 `main.tex:1431`)**: on `[l, u] = [-2, 2]` (`(R₁, R₃)`) with
`α = 1/2`, odd/even symmetry gives `s₂ = -s₁` and `β₂ = -β₁`, so interpolating `β` linearly yields
the identically zero line `0 < 1 = deriv Real.tanh 0`, whereas `tanhDerivRelaxation` holds on
`[-2, 2]`. -/
theorem erratum_appC_table2_r1r3_counterexample :
    ∃ d₁ ∈ Set.Icc (-2 : ℝ) 0, ∃ d₂ ∈ Set.Icc (0 : ℝ) 2,
      tangentSecantGap tanhDeriv tanhSecondDeriv (-2) d₁ = 0 ∧
      tangentSecantGap tanhDeriv tanhSecondDeriv 2 d₂ = 0 ∧
      d₂ = -d₁ ∧
      let α : ℝ := 1 / 2
      let s₁ := tanhSecondDeriv d₁
      let s₂ := tanhSecondDeriv d₂
      let β₁ := tanhDeriv (-2) / s₁ - (-2)
      let β₂ := tanhDeriv 2 / s₂ - 2
      ((factoredAffineFun s₁ β₁).eval (-2) = tanhDeriv (-2) ∧
        (factoredAffineFun s₂ β₂).eval 2 = tanhDeriv 2 ∧
        (factoredAffineFun (α * s₁ + (1 - α) * s₂) (α * β₁ + (1 - α) * β₂)).eval 0 = 0 ∧
        (factoredAffineFun (α * s₁ + (1 - α) * s₂) (α * β₁ + (1 - α) * β₂)).eval 0 <
          deriv Real.tanh 0) ∧
      (∀ y ∈ Set.Icc (-2 : ℝ) 2,
        deriv Real.tanh y ≤
          (tanhDerivRelaxation α (by norm_num) (by norm_num) (-2) 2
            (by norm_num)).upper.eval y) := by
  have hy1_gt : (-1 : ℝ) < tanhDerivInflectNeg := by
    rw [tanhDerivInflectNeg_def]; linarith [tanhDerivInflectPos_lt_one_erratum]
  let g : ℝ → ℝ := fun d ↦ (tangentLine tanhDeriv tanhSecondDeriv d).eval (-2) - tanhDeriv (-2)
  have hcont : ContinuousOn g (Set.Icc tanhDerivInflectNeg 0) := by
    rw [show g = fun d ↦ tanhDeriv d + tanhSecondDeriv d * (-2 - d) - tanhDeriv (-2) from
      funext fun d ↦ by dsimp only [g]; rw [tangentLine_eval]]
    exact ((continuous_tanhDeriv.add (continuous_tanhSecondDeriv.mul
      (continuous_const.sub continuous_id))).sub continuous_const).continuousOn
  have hg_y1 : g tanhDerivInflectNeg < 0 := by
    dsimp only [g]
    rw [tangentLine_eval, tanhDeriv_def, tanh_tanhDerivInflectNeg_sq,
      tanhSecondDeriv_tanhDerivInflectNeg]
    have hsqrt : Real.sqrt 3 < 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsd : (2 / 3 : ℝ) < 4 / (3 * Real.sqrt 3) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))]; linarith
    have hm : 4 / (3 * Real.sqrt 3) * (-2 - tanhDerivInflectNeg) < -2 / 3 := by nlinarith
    have hp : 0 < tanhDeriv (-2) := tanhDeriv_pos (-2)
    linarith
  have hg_0 : 0 < g 0 := by
    dsimp only [g]
    rw [tangentLine_eval, tanhDeriv_zero, tanhSecondDeriv_zero, tanhDeriv_def]
    have hth : Real.tanh (-2) < 0 := Real.tanh_neg_iff.mpr (by norm_num)
    have hsq : 0 < Real.tanh (-2) ^ 2 := sq_pos_of_ne_zero hth.ne
    linarith
  obtain ⟨d₁, hd₁_Ioo, hd₁_eq⟩ := intermediate_value_Ioo tanhDerivInflectNeg_neg.le hcont
    ⟨hg_y1, hg_0⟩
  have hd₁_mem : d₁ ∈ Set.Icc (-2 : ℝ) 0 := ⟨by linarith [hd₁_Ioo.1], hd₁_Ioo.2.le⟩
  have hd₁_ne : (-2 : ℝ) ≠ d₁ := by linarith [hd₁_Ioo.1]
  have hgap₁ : tangentSecantGap tanhDeriv tanhSecondDeriv (-2) d₁ = 0 :=
    (tangentSecantGap_eq_zero_iff tanhDeriv tanhSecondDeriv hd₁_ne).mpr (sub_eq_zero.mp hd₁_eq)
  have hgap₂ : tangentSecantGap tanhDeriv tanhSecondDeriv 2 (-d₁) = 0 := by
    have h1 := hgap₁
    rw [tangentSecantGap_def] at h1 ⊢
    rw [show (2 : ℝ) - -d₁ = -((-2 : ℝ) - d₁) by ring,
      show tanhDeriv 2 = tanhDeriv (-2) from by rw [← tanhDeriv_neg (-2)]; simp,
      tanhDeriv_neg d₁, tanhSecondDeriv_neg, div_neg]
    linarith
  have hs₁_ne : tanhSecondDeriv d₁ ≠ 0 := by
    rw [tanhSecondDeriv_def]
    have hth := Real.tanh_neg_iff.mpr hd₁_Ioo.2
    have hd_pos := tanhDeriv_pos d₁; rw [tanhDeriv_def] at hd_pos
    nlinarith
  have hs₂_ne : tanhSecondDeriv (-d₁) ≠ 0 := by
    rw [tanhSecondDeriv_neg]; exact neg_ne_zero.mpr hs₁_ne
  refine ⟨d₁, hd₁_mem, -d₁, ⟨by linarith [hd₁_Ioo.2], by linarith [hd₁_Ioo.1]⟩,
    hgap₁, hgap₂, rfl, ?_, fun y hy ↦ ?_⟩
  · have hslope : (1 / 2 : ℝ) * tanhSecondDeriv d₁ +
        (1 - 1 / 2) * tanhSecondDeriv (-d₁) = 0 := by
      rw [tanhSecondDeriv_neg]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [factoredAffineFun_eval]; field_simp [hs₁_ne]; ring
    · rw [factoredAffineFun_eval]; field_simp [hs₂_ne]; ring
    · rw [factoredAffineFun_eval, hslope, zero_mul]
    · rw [factoredAffineFun_eval, hslope, zero_mul, Real.deriv_tanh, Real.cosh_zero]
      norm_num
  · exact (tanhDerivRelaxation (1 / 2) (by norm_num) (by norm_num) (-2) 2 (by norm_num)).le_upper y
      hy

/-- **Erratum 4c (Appendix C, `main.tex:1541`)**: `main.tex:1541` states
`y_min = argmin_{y ≤ 0} σ''(y)`, but `σ''(y) ≥ 0` for all `y ≤ 0` and the global minimum of
`σ''` is attained at `y_2 = tanhDerivInflectPos > 0`, where `σ''(y_2) = -4 / (3 * √3) < 0`. -/
theorem erratum_appC_ymin_sign_counterexample :
    (∀ y : ℝ, y ≤ 0 → 0 ≤ iteratedDeriv 2 Real.tanh y) ∧
      0 < tanhDerivInflectPos ∧
      iteratedDeriv 2 Real.tanh tanhDerivInflectPos < 0 ∧
      (∀ y : ℝ, iteratedDeriv 2 Real.tanh tanhDerivInflectPos ≤ iteratedDeriv 2 Real.tanh y) := by
  refine ⟨fun y hy ↦ ?_, tanhDerivInflectPos_pos, ?_, fun y ↦ ?_⟩
  · rw [← tanhSecondDeriv_eq_iteratedDeriv_two_tanh]
    exact tanhSecondDeriv_nonneg_of_nonpos hy
  · rw [← tanhSecondDeriv_eq_iteratedDeriv_two_tanh, tanhSecondDeriv_tanhDerivInflectPos]
    exact neg_lt_zero.mpr (by positivity)
  · rw [← tanhSecondDeriv_eq_iteratedDeriv_two_tanh, ← tanhSecondDeriv_eq_iteratedDeriv_two_tanh]
    exact min_le_tanhSecondDeriv y

/-- **Erratum 4d (Appendix C, Table 2 `(R_1, R_2)`, `main.tex:1429`)**: `main.tex:1429` implicitly
assumes that `τ_{y_1, u_b}(σ', l_b, d_1) = 0` always admits a root `d_1 ∈ [y_1, u_b]`. On
`[l_b, u_b] = [-10, -1/2]`, `y_1 < -1/2 ≤ y_2` holds, yet the tangent-secant gap has no root on
`[y_1, -1/2]`, whereas the repaired `tanhDerivRelaxation` falls back to the secant line and stays
sound. -/
theorem erratum_appC_table2_r1r2_no_tangent_root :
    (-10 : ℝ) ≤ tanhDerivInflectNeg ∧
      tanhDerivInflectNeg < -1 / 2 ∧
      -1 / 2 ≤ tanhDerivInflectPos ∧
      (∀ d ∈ Set.Icc tanhDerivInflectNeg (-1 / 2),
        tangentSecantGap tanhDeriv tanhSecondDeriv (-10) d ≠ 0) ∧
      (∀ y ∈ Set.Icc (-10 : ℝ) (-1 / 2),
        deriv Real.tanh y ≤
          (tanhDerivRelaxation (1 / 2) (by norm_num) (by norm_num) (-10) (-1 / 2)
            (by norm_num)).upper.eval y) := by
  have hexp_lo := five_halves_le_exp_one
  have hexp_hi : Real.exp 1 < 3 := by
    have hle : (6 / 5 : ℝ)⁻¹ ≤ Real.exp (-1 / 6) := by
      have := Real.add_one_le_exp (-1 / 6 : ℝ); norm_num at this ⊢; linarith
    have h6 : Real.exp (1 / 6) ≤ 6 / 5 := by
      rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) hle
    have hpow : Real.exp 1 = Real.exp (1 / 6) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [pow_le_pow_left₀ (Real.exp_pos _).le h6 6, show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
  have hth_half_eq : Real.tanh (1 / 2 : ℝ) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      ← show Real.exp (1 / 2) ^ 2 = Real.exp 1 from by rw [← Real.exp_nat_mul]; norm_num]
    field_simp [(Real.exp_pos (1 / 2)).ne',
      (by positivity : (Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹) / 2 ≠ 0),
      (by positivity : Real.exp (1 / 2) ^ 2 + 1 ≠ 0)]
  have hth_half_lo : (3 / 7 : ℝ) ≤ Real.tanh (1 / 2) := by
    rw [hth_half_eq, le_div_iff₀ (by positivity)]; linarith
  have hth_half_lt : Real.tanh (1 / 2 : ℝ) < 1 / 2 := by
    rw [hth_half_eq, div_lt_iff₀ (by positivity)]; linarith
  have hhalf_lt_inv_sqrt : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
    have hs : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hy1_lt_half : tanhDerivInflectNeg < -1 / 2 := by
    have hlt : (1 / 2 : ℝ) < tanhDerivInflectPos :=
      Real.tanh_strictMono.lt_iff_lt.mp (by rw [tanh_tanhDerivInflectPos]; linarith)
    rw [tanhDerivInflectNeg_def]; linarith
  have hm1_lt_y1 : (-1 : ℝ) < tanhDerivInflectNeg := by
    rw [tanhDerivInflectNeg_def]; linarith [tanhDerivInflectPos_lt_one_erratum]
  have hhalf_le_y2 : (-1 / 2 : ℝ) ≤ tanhDerivInflectPos := by linarith [tanhDerivInflectPos_pos]
  have hant : AntitoneOn tanhSecondDeriv (Set.Icc tanhDerivInflectNeg tanhDerivInflectPos) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_tanhSecondDeriv.continuousOn
      (fun x _ ↦ (hasDerivAt_tanhSecondDeriv x).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hasDerivAt_tanhSecondDeriv y).deriv]
        exact tanhThirdDeriv_nonpos_of_mem_Icc (interior_subset hy)
  refine ⟨by linarith, hy1_lt_half, hhalf_le_y2, fun d hd ↦ ?_, fun y hy ↦ ?_⟩
  · rw [ne_eq, tangentSecantGap_eq_zero_iff tanhDeriv tanhSecondDeriv
        (by linarith [hd.1, hm1_lt_y1]), tangentLine_eval]
    have hsd_ge := hant ⟨hd.1, le_trans hd.2 hhalf_le_y2⟩ ⟨hy1_lt_half.le, hhalf_le_y2⟩ hd.2
    have hsd_half : (9 / 14 : ℝ) ≤ tanhSecondDeriv (-1 / 2) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, tanhSecondDeriv_neg, tanhSecondDeriv_def]; nlinarith
    have hmul : tanhSecondDeriv d * (-10 - d) ≤ (9 / 14 : ℝ) * (-9) := by
      nlinarith [le_trans hsd_half hsd_ge, show -10 - d ≤ (-9 : ℝ) by linarith [hd.1, hm1_lt_y1]]
    linarith [tanhDeriv_le_one d, tanhDeriv_pos (-10)]
  · exact (tanhDerivRelaxation (1 / 2) (by norm_num) (by norm_num) (-10) (-1 / 2)
      (by norm_num)).le_upper y hy

/-- **Erratum 5 (Appendix D.2, `main.tex:1647`)**: `main.tex:1647` omits the minus sign in
`(2 sech x)' = -2 sech x tanh x`. At `x = 1`, `deriv schrodingerInitFun 1 < 0 < 2 sech 1 tanh 1`. -/
theorem erratum_appD2_sech_deriv_sign_counterexample :
    deriv schrodingerInitFun 1 < 0 ∧
      0 < 2 * (1 / Real.cosh 1) * Real.tanh 1 ∧
      deriv schrodingerInitFun 1 ≠ 2 * (1 / Real.cosh 1) * Real.tanh 1 := by
  have ht1 : 0 < Real.tanh 1 := by simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
  have hs1 : schrodingerInitDeriv 1 < 0 := by
    rw [schrodingerInitDeriv_def]; exact div_neg_of_neg_of_pos (by linarith) (Real.cosh_pos 1)
  have hpos : 0 < 2 * (1 / Real.cosh 1) * Real.tanh 1 := by positivity
  rw [(hasDerivAt_schrodingerInitFun 1).deriv]
  exact ⟨hs1, hpos, ne_of_lt (lt_trans hs1 hpos)⟩

end

end Papers.arxiv_2305_10157
