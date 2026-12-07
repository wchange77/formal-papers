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
public import Papers.arxiv_2305_10157.SecondDerivBounds

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Concrete Second-Derivative `∂`-CROWN Witness (`arXiv:2305.10157v1`)

Constructs non-vacuity and strict interior-gap witnesses for **Theorem 2**
(`secondDerivBound_sound`, `secondDerivGlobalBox_sound`, `secondDerivEndToEndBound_sound`,
`secondDerivEndToEndBox_sound`) on concrete 2-layer `Real.tanh` networks (`2 → 2 → 1`) over
`[-1, 1]^2`:

1. `exists_secondDerivEndToEnd_tanh_witness`: certifies all soundness invariants and proves the
   closed-form box separation `lo = -10 < ∂_{x_0^2} u_θ(0)_0 < 0 < 10 = hi`.
2. `exists_secondDeriv_crown_table23_witness`: exercises `PreActivationBounds.ofCrownTanh`
   jointly with the Table 2 (`tanhDerivRelaxation`) and Table 3 (`tanhSecondDerivRelaxation`)
   relaxations on a `2 → 2 → 1` `Real.tanh` network (`[1, 3]` and `[-3, -1]` pre-activations).
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis
open scoped Matrix

noncomputable section

private def witnessBox2 : IntervalBox 2 where
  lo := ![-1, -1]; hi := ![1, 1]; le := fun i ↦ by fin_cases i <;> norm_num

private def witness2L1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1, 2], ![-1, 3]]; bias := ![1, -1]

private def witness2L2 : AffineLayer 2 1 where
  weight := Matrix.of ![![2, -3]]; bias := ![1]

private def witnessTanhDerivRel2 (l u : ℝ) :
    LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2) l u where
  lower := ⟨0, min (1 - Real.tanh l ^ 2) (1 - Real.tanh u ^ 2)⟩
  upper := ⟨0, 1⟩
  lower_le y hy := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]
    have hmono := StrictMono.monotone Real.tanh_strictMono
    have hly : Real.tanh l ≤ Real.tanh y := hmono hy.1
    have hyu : Real.tanh y ≤ Real.tanh u := hmono hy.2
    have hsq : Real.tanh y ^ 2 ≤ max (Real.tanh l ^ 2) (Real.tanh u ^ 2) := by
      rcases le_total 0 (Real.tanh y) with hy0 | hy0
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    rcases le_max_iff.mp hsq with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  le_upper y _ := by
    rw [AffineFun.eval_mk, zero_mul, zero_add]; linarith [sq_nonneg (Real.tanh y)]

private def witnessTanhSecondDerivRel2 (l u : ℝ) :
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

private lemma hybridBackpropReadoutAvg_one_lo2 {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : ∀ k, HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d 1)) ℝ) (j : Fin dOut) (n : Fin (d 0)) (r : Fin dX) :
    (hybridBackpropReadoutAvg 1 d steps W).coeffU_L j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta0 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha0 l n) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffX_L j n r =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta3 l n r +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha3 l n r) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffBias_L j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).beta4 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).alpha4 l n) := by
  rw [hybridBackpropReadoutAvg_def, hybridBackpropAvg_succ, hybridBackpropAvg_zero]
  simp

private lemma hybridBackpropReadoutAvg_one_hi2 {dOut dX : ℕ} (d : ℕ → ℕ)
    (steps : ∀ k, HybridLayerStep (d k) (d (k + 1)) dX)
    (W : Matrix (Fin dOut) (Fin (d 1)) ℝ) (j : Fin dOut) (n : Fin (d 0)) (r : Fin dX) :
    (hybridBackpropReadoutAvg 1 d steps W).coeffU_U j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha0 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta0 l n) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffX_U j n r =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha3 l n r +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta3 l n r) ∧
      (hybridBackpropReadoutAvg 1 d steps W).coeffBias_U j n =
        ∑ l : Fin (d 1), (NumericalAnalysis.posPart (W j l) * (steps 0).alpha4 l n +
          NumericalAnalysis.negPart (W j l) * (steps 0).beta4 l n) := by
  rw [hybridBackpropReadoutAvg_def, hybridBackpropAvg_succ, hybridBackpropAvg_zero]
  simp

private abbrev witness2Chain : ANNChain 2 1 :=
  ANNChain.cons witness2L1 (ANNChain.single witness2L2)

private abbrev witness2ANN : ANN := ⟨2, 1, witness2Chain⟩

private def witness2LinBounds :
    (k : ℕ) → AffineVecBound (witness2ANN.dimAt (k + 1)) witness2ANN.inDim
  | 0 =>
    { matL := Matrix.of fun j n ↦
        if j.1 = 0 then (if n.1 = 0 then 1 else 2) else (if n.1 = 0 then -1 else 3)
      matU := Matrix.of fun j n ↦
        if j.1 = 0 then (if n.1 = 0 then 1 else 2) else (if n.1 = 0 then -1 else 3)
      biasL := fun j ↦ if j.1 = 0 then 1 else -1
      biasU := fun j ↦ if j.1 = 0 then 1 else -1 }
  | 1 => { matL := 0, matU := 0, biasL := fun _ ↦ -6, biasU := fun _ ↦ 6 }
  | _ + 2 => { matL := 0, matU := 0, biasL := 0, biasU := 0 }

private def witness2BoxBounds : (k : ℕ) → IntervalBox (witness2ANN.dimAt (k + 1))
  | 0 =>
    { lo := fun j ↦ if j.1 = 0 then -2 else -5
      hi := fun j ↦ if j.1 = 0 then 4 else 3
      le := fun j ↦ by split_ifs <;> norm_num }
  | 1 => { lo := fun _ ↦ -6, hi := fun _ ↦ 6, le := fun _ ↦ by norm_num }
  | _ + 2 => { lo := 0, hi := 0, le := fun _ ↦ le_rfl }

private lemma witness2_preAct0 (x : Fin 2 → ℝ) (j : Fin (witness2ANN.dimAt 1)) :
    witness2ANN.preAct Real.tanh 0 x j = witness2L1.eval x (j.cast (by decide)) := by
  rw [ANN.preAct_zero, ANN.layerAt_mk, ANNChain.layerAt_cons_zero]; rfl

private lemma witness2_preAct1 (x : Fin 2 → ℝ) (j : Fin (witness2ANN.dimAt 2)) :
    witness2ANN.preAct Real.tanh 1 x j =
      witness2L2.eval (multidimAct Real.tanh (witness2L1.eval x)) (j.cast (by decide)) := by
  rw [ANN.preAct_mk, ANNChain.preAct_cons_succ, ANNChain.preAct_single_zero]; rfl

private lemma witness2_lin_sound (k : ℕ) (x : Fin witness2ANN.inDim → ℝ)
    (_hx : x ∈ {y | witnessBox2.mem y}) (j : Fin (witness2ANN.dimAt (k + 1))) :
    (witness2LinBounds k).lowerEval x j ≤ witness2ANN.preAct Real.tanh k x j ∧
      witness2ANN.preAct Real.tanh k x j ≤ (witness2LinBounds k).upperEval x j := by
  rcases k with _ | _ | k
  · rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, witness2_preAct0]
    have hdim1 : witness2ANN.dimAt 1 = 2 := by decide
    have hj2 : j.1 = 0 ∨ j.1 = 1 := by have := Nat.lt_of_lt_of_eq j.isLt hdim1; omega
    rcases hj2 with hj0 | hj1
    · have hj0' : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hj0'
      have hml0 : (witness2LinBounds 0).matL ⟨0, by decide⟩ = ![1, 2] := by
        ext n; fin_cases n <;> rfl
      have hmu0 : (witness2LinBounds 0).matU ⟨0, by decide⟩ = ![1, 2] := by
        ext n; fin_cases n <;> rfl
      have hbl0 : (witness2LinBounds 0).biasL ⟨0, by decide⟩ = 1 := by
        simp [-Fin.val_eq_zero_iff, witness2LinBounds]
      have hbu0 : (witness2LinBounds 0).biasU ⟨0, by decide⟩ = 1 := by
        simp [-Fin.val_eq_zero_iff, witness2LinBounds]
      have hc0 : (⟨0, by decide⟩ : Fin (witness2ANN.dimAt 1)).cast (by decide) = (0 : Fin 2) :=
        rfl
      rw [hml0, hmu0, hbl0, hbu0, hc0]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        witness2L1, AffineLayer.eval_apply, Matrix.mulVec, Matrix.of_apply, Fin.isValue]
      constructor <;> linarith
    · have hj1' : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst hj1'
      have hml1 : (witness2LinBounds 0).matL ⟨1, by decide⟩ = ![-1, 3] := by
        ext n; fin_cases n <;> rfl
      have hmu1 : (witness2LinBounds 0).matU ⟨1, by decide⟩ = ![-1, 3] := by
        ext n; fin_cases n <;> rfl
      have hbl1 : (witness2LinBounds 0).biasL ⟨1, by decide⟩ = -1 := by
        simp [-Fin.val_eq_zero_iff, witness2LinBounds]
      have hbu1 : (witness2LinBounds 0).biasU ⟨1, by decide⟩ = -1 := by
        simp [-Fin.val_eq_zero_iff, witness2LinBounds]
      have hc1 : (⟨1, by decide⟩ : Fin (witness2ANN.dimAt 1)).cast (by decide) = (1 : Fin 2) :=
        rfl
      rw [hml1, hmu1, hbl1, hbu1, hc1]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        witness2L1, AffineLayer.eval_apply, Matrix.mulVec, Matrix.of_apply, Fin.isValue]
      constructor <;> linarith
  · rw [AffineVecBound.lowerEval_apply, AffineVecBound.upperEval_apply, witness2_preAct1]
    have hdim2 : witness2ANN.dimAt 2 = 1 := by decide
    have hj0 : j.1 = 0 := by have := Nat.lt_of_lt_of_eq j.isLt hdim2; omega
    have hj0' : j = ⟨0, by decide⟩ := Fin.ext hj0
    subst hj0'
    have hml : (witness2LinBounds 1).matL ⟨0, by decide⟩ = 0 := rfl
    have hmu : (witness2LinBounds 1).matU ⟨0, by decide⟩ = 0 := rfl
    have hbl : (witness2LinBounds 1).biasL ⟨0, by decide⟩ = -6 := rfl
    have hbu : (witness2LinBounds 1).biasU ⟨0, by decide⟩ = 6 := rfl
    have hc2 : (⟨0, by decide⟩ : Fin (witness2ANN.dimAt 2)).cast (by decide) = (0 : Fin 1) :=
      rfl
    rw [hml, hmu, hbl, hbu, hc2, zero_dotProduct, zero_add]
    have ht0 : -1 < Real.tanh (witness2L1.eval x 0) ∧ Real.tanh (witness2L1.eval x 0) < 1 :=
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have ht1 : -1 < Real.tanh (witness2L1.eval x 1) ∧ Real.tanh (witness2L1.eval x 1) < 1 :=
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, witness2L2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, multidimAct_apply, Fin.isValue]
      at ht0 ht1 ⊢
    constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
  · have hdim : witness2ANN.dimAt (k + 2 + 1) = 0 :=
      witness2Chain.dimAt_eq_zero_of_gt (by simp [witness2Chain])
    exact absurd (Nat.lt_of_lt_of_eq j.isLt hdim) (Nat.not_lt_zero _)

private lemma witness2_box_sound (k : ℕ) (x : Fin witness2ANN.inDim → ℝ)
    (hx : x ∈ {y | witnessBox2.mem y}) (j : Fin (witness2ANN.dimAt (k + 1))) :
    (witness2BoxBounds k).lo j ≤ witness2ANN.preAct Real.tanh k x j ∧
      witness2ANN.preAct Real.tanh k x j ≤ (witness2BoxBounds k).hi j := by
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
  have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx 1
  rcases k with _ | _ | k
  · rw [witness2_preAct0]
    have hdim1 : witness2ANN.dimAt 1 = 2 := by decide
    have hj2 : j.1 = 0 ∨ j.1 = 1 := by have := Nat.lt_of_lt_of_eq j.isLt hdim1; omega
    rcases hj2 with hj0 | hj1
    · have hj0' : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hj0'
      have hlo : (witness2BoxBounds 0).lo ⟨0, by decide⟩ = -2 := by
        simp [-Fin.val_eq_zero_iff, witness2BoxBounds]
      have hhi : (witness2BoxBounds 0).hi ⟨0, by decide⟩ = 4 := by
        simp [-Fin.val_eq_zero_iff, witness2BoxBounds]
      have hc0 : (⟨0, by decide⟩ : Fin (witness2ANN.dimAt 1)).cast (by decide) = (0 : Fin 2) :=
        rfl
      rw [hlo, hhi, hc0]
      simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        witness2L1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      constructor <;> linarith
    · have hj1' : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst hj1'
      have hlo : (witness2BoxBounds 0).lo ⟨1, by decide⟩ = -5 := by
        simp [-Fin.val_eq_zero_iff, witness2BoxBounds]
      have hhi : (witness2BoxBounds 0).hi ⟨1, by decide⟩ = 3 := by
        simp [-Fin.val_eq_zero_iff, witness2BoxBounds]
      have hc1 : (⟨1, by decide⟩ : Fin (witness2ANN.dimAt 1)).cast (by decide) = (1 : Fin 2) :=
        rfl
      rw [hlo, hhi, hc1]
      simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        witness2L1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      constructor <;> linarith
  · rw [witness2_preAct1]
    have hdim2 : witness2ANN.dimAt 2 = 1 := by decide
    have hj0 : j.1 = 0 := by have := Nat.lt_of_lt_of_eq j.isLt hdim2; omega
    have hj0' : j = ⟨0, by decide⟩ := Fin.ext hj0
    subst hj0'
    have hlo : (witness2BoxBounds 1).lo ⟨0, by decide⟩ = -6 := rfl
    have hhi : (witness2BoxBounds 1).hi ⟨0, by decide⟩ = 6 := rfl
    have hc2 : (⟨0, by decide⟩ : Fin (witness2ANN.dimAt 2)).cast (by decide) = (0 : Fin 1) :=
      rfl
    rw [hlo, hhi, hc2]
    have ht0 : -1 < Real.tanh (witness2L1.eval x 0) ∧ Real.tanh (witness2L1.eval x 0) < 1 :=
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have ht1 : -1 < Real.tanh (witness2L1.eval x 1) ∧ Real.tanh (witness2L1.eval x 1) < 1 :=
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, witness2L2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, multidimAct_apply, Fin.isValue]
      at ht0 ht1 ⊢
    constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2]
  · have hdim : witness2ANN.dimAt (k + 2 + 1) = 0 :=
      witness2Chain.dimAt_eq_zero_of_gt (by simp [witness2Chain])
    exact absurd (Nat.lt_of_lt_of_eq j.isLt hdim) (Nat.not_lt_zero _)

private def witness2PreBounds :
    PreActivationBounds witness2ANN Real.tanh {x | witnessBox2.mem x} where
  linBounds := witness2LinBounds
  boxBounds := witness2BoxBounds
  lin_sound := witness2_lin_sound
  box_sound := witness2_box_sound

/-- Non-vacuity and strict interior-gap witness for **Theorem 2** (`secondDerivEndToEndBound`
and `secondDerivEndToEndBox`) on a concrete 2-layer `Real.tanh` network (`2 → 2 → 1`) over
`[-1, 1]^2`: certifies `lo = -10 < ∂_{x_0^2} u_θ(0)_0 < 0 < 10 = hi`. -/
theorem exists_secondDerivEndToEnd_tanh_witness :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
      (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
      (i₀ : Fin Φ.inDim) (j₀ : Fin Φ.outDim),
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧ i₀.1 = 0 ∧ j₀.1 = 0 ∧
      (∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1) ∧
      (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).IsSoundOn
        (partialDeriv2 i₀ (Φ.realize Real.tanh)) {x | B.mem x} ∧
      (∀ x : Fin Φ.inDim → ℝ, B.mem x →
        (secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).mem
          (partialDeriv2 i₀ (Φ.realize Real.tanh) x)) ∧
      (secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).lo j₀ <
        partialDeriv2 i₀ (Φ.realize Real.tanh) 0 j₀ ∧
      partialDeriv2 i₀ (Φ.realize Real.tanh) 0 j₀ < 0 ∧
      0 < (secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).hi j₀ := by
  let Φ : ANN := witness2ANN
  let P : PreActivationBounds Φ Real.tanh {x | witnessBox2.mem x} := witness2PreBounds
  let rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (fun y ↦ 1 - Real.tanh y ^ 2)
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ witnessTanhDerivRel2 ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ witnessTanhSecondDerivRel2 ((P.boxBounds k).lo j) ((P.boxBounds k).hi j)
  let η₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let η₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let γ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ζ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ρ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ := fun _ _ ↦ 1 / 2
  let τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ := fun _ _ ↦ 1 / 2
  have hdim0 : Φ.dimAt 0 = 2 := by decide
  have hdim1 : Φ.dimAt 1 = 2 := by decide
  let i₀ : Fin (Φ.dimAt (0 + 1)) := ⟨0, by decide⟩
  let i₁ : Fin (Φ.dimAt (0 + 1)) := ⟨1, by decide⟩
  let r₀ : Fin (Φ.dimAt 0) := ⟨0, by decide⟩
  let r₁ : Fin (Φ.dimAt 0) := ⟨1, by decide⟩
  have hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [η₁]
  have hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [ζ₁]
  have hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [η₂]
  have hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [γ₂]
  have hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [ζ₂]
  have hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [δ₂]
  have hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [ρ₂]
  have hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [τ₂]
  let z1B := firstDerivHiddenBound Φ witnessBox2 P rel1 η₁ ζ₁ 0
  let jacB := layerJacobianBound Φ P rel1
  have hsound := secondDerivEndToEndBound_sound Φ witnessBox2 P rel1 rel2
    η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0 hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh
    hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂
  have hbox : ∀ x : Fin Φ.inDim → ℝ, witnessBox2.mem x →
      (secondDerivEndToEndBox Φ witnessBox2 P rel1 rel2
        η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).mem (partialDeriv2 0 (Φ.realize Real.tanh) x) :=
    fun _ hx ↦ secondDerivEndToEndBox_sound Φ witnessBox2 P rel1 rel2
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0 hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh
      hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ hx
  have hw0 : witness2L1.weight *ᵥ Pi.single 0 1 = ![1, -1] := by
    ext j; fin_cases j <;> simp [witness2L1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hval0 : partialDeriv2 0 (Φ.realize Real.tanh) 0 0 =
      -10 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2) := by
    have hpd2 := congrFun
      (partialDeriv2_realize_eq' witness2ANN hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh 0 0)
      0
    have hsucc := secondDerivPost_succ witness2ANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
      (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) 0 (by decide : 0 + 1 < witness2ANN.length)
      0
    rw [secondDerivOut_def] at hpd2
    have hpd2' : partialDeriv2 0 (witness2ANN.realize Real.tanh) 0 0 =
        (witness2L2.weight *ᵥ
          secondDerivPost witness2ANN Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2)
            (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) 0 (0 + 1) 0) 0 := hpd2
    rw [hsucc, firstDerivPost_zero, secondDerivPost_zero, Matrix.mulVec_zero, ANN.preAct_zero]
      at hpd2'
    simp only [Pi.zero_apply, mul_zero, add_zero] at hpd2'
    have hpd2'' : partialDeriv2 0 (witness2ANN.realize Real.tanh) 0 0 =
        (witness2L2.weight *ᵥ fun j : Fin 2 ↦
          (-2 * Real.tanh (witness2L1.eval 0 j) * (1 - Real.tanh (witness2L1.eval 0 j) ^ 2)) *
            (witness2L1.weight *ᵥ Pi.single 0 1) j ^ 2) 0 := hpd2'
    rw [hw0] at hpd2''
    simp only [Matrix.mulVec, dotProduct, witness2L2, witness2L1, AffineLayer.eval_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
      Pi.zero_apply] at hpd2''
    change partialDeriv2 0 (witness2ANN.realize Real.tanh) 0 0 = _
    rw [hpd2'', show (-1 : ℝ) * 0 + 3 * 0 + -1 = -(1 : ℝ) by norm_num, Real.tanh_neg]
    ring_nf
  have hsing0 : (Pi.single ((0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm) (1 : ℝ) :
      Fin (Φ.dimAt 0) → ℝ) r₀ = 1 := by
    change (Pi.single r₀ (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) r₀ = 1; simp
  have hsing1 : (Pi.single ((0 : Fin Φ.inDim).cast Φ.dimAt_zero.symm) (1 : ℝ) :
      Fin (Φ.dimAt 0) → ℝ) r₁ = 0 := by
    change (Pi.single r₀ (1 : ℝ) : Fin (Φ.dimAt 0) → ℝ) r₁ = 0
    have hne : r₁ ≠ r₀ := by decide
    simp [hne]
  have hz1_0 : (z1B 0).matL = 0 ∧ (z1B 0).matU = 0 ∧
      (z1B 0).biasL r₀ = 1 ∧ (z1B 0).biasU r₀ = 1 ∧
      (z1B 0).biasL r₁ = 0 ∧ (z1B 0).biasU r₁ = 0 := by
    refine ⟨firstDerivHiddenBound_zero_matL _ _ _ _ _ _ _,
      firstDerivHiddenBound_zero_matU _ _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · rw [firstDerivHiddenBound_zero_biasL]; exact hsing0
    · rw [firstDerivHiddenBound_zero_biasU]; exact hsing0
    · rw [firstDerivHiddenBound_zero_biasL]; exact hsing1
    · rw [firstDerivHiddenBound_zero_biasU]; exact hsing1
  have hz1box_0 : ((z1B 0).concretize witnessBox2).lo r₀ = 1 ∧
      ((z1B 0).concretize witnessBox2).hi r₀ = 1 ∧
      ((z1B 0).concretize witnessBox2).lo r₁ = 0 ∧
      ((z1B 0).concretize witnessBox2).hi r₁ = 0 := by
    dsimp only [z1B]
    have hcon := firstDerivHiddenBound_concretize_eq Φ witnessBox2 P rel1 η₁ ζ₁ 0 0
    rw [hcon, firstDerivHiddenBox_zero_lo, firstDerivHiddenBox_zero_hi]
    exact ⟨hsing0, hsing0, hsing1, hsing1⟩
  have hjac_mat : ∀ (j : Fin (Φ.dimAt (0 + 1))) (n : Fin (Φ.dimAt 0)),
      (jacB 0 j).matL n = 0 ∧ (jacB 0 j).matU n = 0 := by
    intro j n
    have hs1 : (rel1 0 j).lower.slope = 0 ∧ (rel1 0 j).upper.slope = 0 := ⟨rfl, rfl⟩
    have hi0 : jacIota0 Φ P rel1 0 j n = 0 := by
      rw [jacIota0_def, hs1.1, hs1.2]; simp
    have hl0 : jacLambda0 Φ P rel1 0 j n = 0 := by
      rw [jacLambda0_def, hs1.1, hs1.2]; simp
    refine ⟨?_, ?_⟩
    · rw [layerJacobianBound_matL, jacLambda2_def, hl0,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_smul, zero_add,
        zero_smul]
    · rw [layerJacobianBound_matU, jacIota2_def, hi0,
        NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero, zero_smul, zero_add,
        zero_smul]
  have hw00 : (Φ.layerAt 0).weight i₀ r₀ = 1 := by
    simp [Φ, witness2ANN, witness2Chain, i₀, r₀, witness2L1]
  have hw01 : (Φ.layerAt 0).weight i₀ r₁ = 2 := by
    simp [Φ, witness2ANN, witness2Chain, i₀, r₁, witness2L1]
  have hw10 : (Φ.layerAt 0).weight i₁ r₀ = -1 := by
    simp [Φ, witness2ANN, witness2Chain, i₁, r₀, witness2L1]
  have hw11 : (Φ.layerAt 0).weight i₁ r₁ = 3 := by
    simp [Φ, witness2ANN, witness2Chain, i₁, r₁, witness2L1]
  have hE_mat : ∀ j, (secondDerivWeightedFirstBound Φ z1B 0).matL j = 0 ∧
      (secondDerivWeightedFirstBound Φ z1B 0).matU j = 0 := fun j ↦ by
    refine ⟨?_, ?_⟩
    · rw [secondDerivWeightedFirstBound_matL, hz1_0.1, hz1_0.2.1, Matrix.mul_zero,
        Matrix.mul_zero, add_zero]; rfl
    · rw [secondDerivWeightedFirstBound_matU, hz1_0.1, hz1_0.2.1, Matrix.mul_zero,
        Matrix.mul_zero, add_zero]; rfl
  have hE_bias0 : (secondDerivWeightedFirstBound Φ z1B 0).biasL i₀ = 1 ∧
      (secondDerivWeightedFirstBound Φ z1B 0).biasU i₀ = 1 := by
    have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f r₀ + f r₁ := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr hdim0).symm f, Fin.sum_univ_two]; rfl
    rw [secondDerivWeightedFirstBound_biasL, secondDerivWeightedFirstBound_biasU]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hsum0, matPos_apply, matNeg_apply,
      hw00, hw01, hz1_0.2.2.1, hz1_0.2.2.2.1, hz1_0.2.2.2.2.1, hz1_0.2.2.2.2.2]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hE_bias1 : (secondDerivWeightedFirstBound Φ z1B 0).biasL i₁ = -1 ∧
      (secondDerivWeightedFirstBound Φ z1B 0).biasU i₁ = -1 := by
    have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f r₀ + f r₁ := fun f ↦ by
      rw [← Equiv.sum_comp (finCongr hdim0).symm f, Fin.sum_univ_two]; rfl
    rw [secondDerivWeightedFirstBound_biasL, secondDerivWeightedFirstBound_biasU]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hsum0, matPos_apply, matNeg_apply,
      hw10, hw11, hz1_0.2.2.1, hz1_0.2.2.2.1, hz1_0.2.2.2.2.1, hz1_0.2.2.2.2.2]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hz1_0_snd : (z1B 0).IsSoundOn
      (firstDerivPost Φ Real.tanh (fun y ↦ 1 - Real.tanh y ^ 2) 0 0) {x | witnessBox2.mem x} :=
    (firstDerivHiddenBound_sound Φ witnessBox2 P rel1 η₁ ζ₁ hη₁ hζ₁ 0 0 (by decide)).1
  have hθ0 : (secondDerivWeightedFirstBox Φ z1B witnessBox2 0).lo i₀ = 1 ∧
      (secondDerivWeightedFirstBox Φ z1B witnessBox2 0).hi i₀ = 1 := by
    rw [secondDerivWeightedFirstBox_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq witnessBox2 _
        (secondDerivWeightedFirstBound_sound Φ z1B hz1_0_snd) i₀,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
      (hE_mat i₀).1, (hE_mat i₀).2, hE_bias0.1, hE_bias0.2,
      vecPos_def, vecNeg_def]
    simp
  have hθ1 : (secondDerivWeightedFirstBox Φ z1B witnessBox2 0).lo i₁ = -1 ∧
      (secondDerivWeightedFirstBox Φ z1B witnessBox2 0).hi i₁ = -1 := by
    rw [secondDerivWeightedFirstBox_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq witnessBox2 _
        (secondDerivWeightedFirstBound_sound Φ z1B hz1_0_snd) i₁,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
      (hE_mat i₁).1, (hE_mat i₁).2, hE_bias1.1, hE_bias1.2,
      vecPos_def, vecNeg_def]
    simp
  have hH_mat : ∀ (j : Fin (Φ.dimAt (0 + 1))) (r : Fin Φ.inDim),
      (secondDerivSigma2Bound Φ P rel2 0).matL j r = 0 ∧
      (secondDerivSigma2Bound Φ P rel2 0).matU j r = 0 := fun j r ↦ by
    have hs2 : (rel2 0 j).lower.slope = 0 ∧ (rel2 0 j).upper.slope = 0 := ⟨rfl, rfl⟩
    rw [secondDerivSigma2Bound_matL_apply, secondDerivSigma2Bound_matU_apply, hs2.1, hs2.2]
    simp
  have hH_bias : ∀ j : Fin (Φ.dimAt (0 + 1)),
      (secondDerivSigma2Bound Φ P rel2 0).biasL j = -2 ∧
      (secondDerivSigma2Bound Φ P rel2 0).biasU j = 2 := fun j ↦ by
    have hs2 : (rel2 0 j).lower.slope = 0 ∧ (rel2 0 j).upper.slope = 0 := ⟨rfl, rfl⟩
    have hi2 : (rel2 0 j).lower.intercept = -2 ∧ (rel2 0 j).upper.intercept = 2 := ⟨rfl, rfl⟩
    rw [secondDerivSigma2Bound_biasL_apply, secondDerivSigma2Bound_biasU_apply,
      hs2.1, hs2.2, hi2.1, hi2.2]
    simp
  have hι : ∀ j : Fin (Φ.dimAt (0 + 1)),
      (secondDerivSigma2Box Φ witnessBox2 P rel2 0).lo j = -2 ∧
      (secondDerivSigma2Box Φ witnessBox2 P rel2 0).hi j = 2 := fun j ↦ by
    rw [secondDerivSigma2Box_def, AffineVecBound.concretize_lo,
      AffineVecBound.concretize_hi_eq witnessBox2 _ (secondDerivSigma2Bound_sound Φ P rel2 0) j,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def]
    simp only [(hH_mat j _).1, (hH_mat j _).2, (hH_bias j).1, (hH_bias j).2,
      vecPos_def, vecNeg_def, NumericalAnalysis.posPart_zero, NumericalAnalysis.negPart_zero,
      dotProduct, zero_mul, Finset.sum_const_zero, add_zero, zero_add, and_self]
  have hm_mat : ∀ (j : Fin (Φ.dimAt (0 + 1))) (n : Fin (Φ.dimAt 0)),
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) j).matL n = 0 ∧
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) j).matU n = 0 := by
    intro j n
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
    · rw [layerMixedDerivBound_matL]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hE_mat j).1, (hE_mat j).2,
        Pi.zero_apply, (hH_mat j r).1, (hH_mat j r).2, mul_zero, add_zero]
    · rw [layerMixedDerivBound_matU]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hE_mat j).1, (hE_mat j).2,
        Pi.zero_apply, (hH_mat j r).1, (hH_mat j r).2, mul_zero, add_zero]
  have hm_bias00 :
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₀).biasL r₀ = -2 ∧
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₀).biasU r₀ = 2 := by
    simp only [layerMixedDerivBound_biasL, layerMixedDerivBound_biasU,
      mixedLo0_def, mixedLo1_def, mixedLo2_def, mixedUp0_def, mixedUp1_def, mixedUp2_def,
      secondDerivUpsilonL_def, secondDerivUpsilonU_def,
      secondDerivNuU0_eq, secondDerivNuU1_eq, secondDerivNuU2_eq,
      secondDerivNuL0_eq, secondDerivNuL1_eq, secondDerivNuL2_eq,
      hθ0.1, hθ0.2, (hι i₀).1, (hι i₀).2, hw00, hE_bias0.1, hE_bias0.2,
      (hH_bias i₀).1, (hH_bias i₀).2]
    dsimp [ρ₂, τ₂]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hm_bias10 :
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₁).biasL r₀ = -2 ∧
      (layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₁).biasU r₀ = 2 := by
    simp only [layerMixedDerivBound_biasL, layerMixedDerivBound_biasU,
      mixedLo0_def, mixedLo1_def, mixedLo2_def, mixedUp0_def, mixedUp1_def, mixedUp2_def,
      secondDerivUpsilonL_def, secondDerivUpsilonU_def,
      secondDerivNuU0_eq, secondDerivNuU1_eq, secondDerivNuU2_eq,
      secondDerivNuL0_eq, secondDerivNuL1_eq, secondDerivNuL2_eq,
      hθ1.1, hθ1.2, (hι i₁).1, (hι i₁).2, hw10, hE_bias1.1, hE_bias1.2,
      (hH_bias i₁).1, (hH_bias i₁).2]
    dsimp [ρ₂, τ₂]
    norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hmbox00 :
      ((layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₀).concretize
        witnessBox2).lo r₀ = -2 ∧
      ((layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₀).concretize
        witnessBox2).hi r₀ = 2 := by
    have hms := layerMixedDerivBound_sound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₀ 0
      hz1_0_snd (hρ₂ 0 i₀) (hτ₂ 0 i₀)
    rw [AffineVecBound.concretize_lo, AffineVecBound.concretize_hi_eq witnessBox2 _ hms r₀,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
      (hm_mat i₀ r₀).1, (hm_mat i₀ r₀).2, hm_bias00.1, hm_bias00.2]
    simp [vecPos_def, vecNeg_def]
  have hmbox10 :
      ((layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₁).concretize
        witnessBox2).lo r₀ = -2 ∧
      ((layerMixedDerivBound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₁).concretize
        witnessBox2).hi r₀ = 2 := by
    have hms := layerMixedDerivBound_sound Φ witnessBox2 P z1B rel2 0 (ρ₂ 0) (τ₂ 0) i₁ 0
      hz1_0_snd (hρ₂ 0 i₁) (hτ₂ 0 i₁)
    rw [AffineVecBound.concretize_lo, AffineVecBound.concretize_hi_eq witnessBox2 _ hms r₀,
      IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
      (hm_mat i₁ r₀).1, (hm_mat i₁ r₀).2, hm_bias10.1, hm_bias10.2]
    simp [vecPos_def, vecNeg_def]
  have hstep_r : ∀ (j : Fin (Φ.dimAt (0 + 1))) (n : Fin (Φ.dimAt 0)),
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).beta3 j n = 0 ∧
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).alpha3 j n = 0 := fun j n ↦ by
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta3, secondDerivBeta5_def]
      simp only [hz1_0.1, hz1_0.2.1, (hm_mat j n).1, (hm_mat j n).2,
        (hjac_mat j n).1, (hjac_mat j n).2, Pi.add_apply, Pi.smul_apply, Matrix.zero_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_alpha3, secondDerivAlpha5_def]
      simp only [hz1_0.1, hz1_0.2.1, (hm_mat j n).1, (hm_mat j n).2,
        (hjac_mat j n).1, (hjac_mat j n).2, Pi.add_apply, Pi.smul_apply, Matrix.zero_apply,
        Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
  have hstep_r1 : ∀ j : Fin (Φ.dimAt (0 + 1)),
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).beta4 j r₁ = 0 ∧
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).alpha4 j r₁ = 0 := fun j ↦ by
    have hz2_lo : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).lo r₁ = 0 := by rw [secondDerivHiddenBox_zero_lo]; rfl
    have hz2_hi : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).hi r₁ = 0 := by rw [secondDerivHiddenBox_zero_hi]; rfl
    refine ⟨?_, ?_⟩
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta4, secondDerivBeta6_def,
        secondDerivBeta1_eq, secondDerivBeta3_eq, secondDerivBeta4_eq,
        hz1box_0.2.2.1, hz1box_0.2.2.2, hz2_lo, hz2_hi, hz1_0.2.2.2.2.1, hz1_0.2.2.2.2.2]
      simp only [mul_zero, add_zero, NumericalAnalysis.posPart_zero,
        NumericalAnalysis.negPart_zero, zero_mul, sub_zero]
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_alpha4, secondDerivAlpha6_def,
        secondDerivAlpha1_eq, secondDerivAlpha3_eq, secondDerivAlpha4_eq,
        hz1box_0.2.2.1, hz1box_0.2.2.2, hz2_lo, hz2_hi, hz1_0.2.2.2.2.1, hz1_0.2.2.2.2.2]
      simp only [mul_zero, add_zero, NumericalAnalysis.posPart_zero,
        NumericalAnalysis.negPart_zero, zero_mul, sub_zero]
  have hstep_b0 :
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).beta4 i₀ r₀ = -2 ∧
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).alpha4 i₀ r₀ = 2 := by
    have hz2_lo : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).lo r₀ = 0 := by rw [secondDerivHiddenBox_zero_lo]; rfl
    have hz2_hi : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).hi r₀ = 0 := by rw [secondDerivHiddenBox_zero_hi]; rfl
    refine ⟨?_, ?_⟩
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta4, secondDerivBeta6_def,
        secondDerivBeta0_eq, secondDerivBeta1_eq, secondDerivBeta3_eq, secondDerivBeta4_eq,
        hz1box_0.1, hz1box_0.2.1, hz2_lo, hz2_hi, hmbox00.1, hmbox00.2,
        hz1_0.2.2.1, hz1_0.2.2.2.1, hm_bias00.1, hm_bias00.2]
      dsimp [η₂, γ₂, ζ₂, δ₂]
      norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_alpha4, secondDerivAlpha6_def,
        secondDerivAlpha0_eq, secondDerivAlpha1_eq, secondDerivAlpha3_eq, secondDerivAlpha4_eq,
        hz1box_0.1, hz1box_0.2.1, hz2_lo, hz2_hi, hmbox00.1, hmbox00.2,
        hz1_0.2.2.1, hz1_0.2.2.2.1, hm_bias00.1, hm_bias00.2]
      dsimp [η₂, γ₂, ζ₂, δ₂]
      norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hstep_b1 :
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).beta4 i₁ r₀ = -2 ∧
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).alpha4 i₁ r₀ = 2 := by
    have hz2_lo : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).lo r₀ = 0 := by rw [secondDerivHiddenBox_zero_lo]; rfl
    have hz2_hi : (secondDerivHiddenBox Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).hi r₀ = 0 := by rw [secondDerivHiddenBox_zero_hi]; rfl
    refine ⟨?_, ?_⟩
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_beta4, secondDerivBeta6_def,
        secondDerivBeta0_eq, secondDerivBeta1_eq, secondDerivBeta3_eq, secondDerivBeta4_eq,
        hz1box_0.1, hz1box_0.2.1, hz2_lo, hz2_hi, hmbox10.1, hmbox10.2,
        hz1_0.2.2.1, hz1_0.2.2.2.1, hm_bias10.1, hm_bias10.2]
      dsimp [η₂, γ₂, ζ₂, δ₂]
      norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
    · rw [secondDerivLayerStep_def, secondDerivLayerStepAt_alpha4, secondDerivAlpha6_def,
        secondDerivAlpha0_eq, secondDerivAlpha1_eq, secondDerivAlpha3_eq, secondDerivAlpha4_eq,
        hz1box_0.1, hz1box_0.2.1, hz2_lo, hz2_hi, hmbox10.1, hmbox10.2,
        hz1_0.2.2.1, hz1_0.2.2.2.1, hm_bias10.1, hm_bias10.2]
      dsimp [η₂, γ₂, ζ₂, δ₂]
      norm_num [NumericalAnalysis.posPart_def, NumericalAnalysis.negPart_def]
  have hsum1 : ∀ f : Fin (Φ.dimAt 1) → ℝ, (∑ j, f j) = f i₀ + f i₁ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr hdim1).symm f, Fin.sum_univ_two]; rfl
  have hsum0 : ∀ f : Fin (Φ.dimAt 0) → ℝ, (∑ r, f r) = f r₀ + f r₁ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr hdim0).symm f, Fin.sum_univ_two]; rfl
  have hw0 : outputWeightMatrix Φ 0 i₀ = 2 := by
    change outputWeightMatrix Φ 0 ⟨0, by decide⟩ = 2
    rw [outputWeightMatrix_apply]; simp [Φ, witness2ANN, witness2Chain, witness2L2]
  have hw1 : outputWeightMatrix Φ 0 i₁ = -3 := by
    change outputWeightMatrix Φ 0 ⟨1, by decide⟩ = -3
    rw [outputWeightMatrix_apply]; simp [Φ, witness2ANN, witness2Chain, witness2L2]
  have hpos_dim : Φ.HasPosDims := by simp [Φ, witness2ANN, witness2Chain]
  have hlo_eq : (secondDerivEndToEndBox Φ witnessBox2 P rel1 rel2
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).lo 0 = -10 := by
    rw [secondDerivEndToEndBox_def, secondDerivEndToEndBound_def]
    rw [← secondDerivGlobalBox_def Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂]
    rw [secondDerivGlobalBox_lo_coordSum Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ hpos_dim 0]
    let cb1 := hybridBackpropReadoutAvg 1 Φ.dimAt
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂)
      (outputWeightMatrix Φ)
    have hcb := hybridBackpropReadoutAvg_one_lo2 Φ.dimAt
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂)
      (outputWeightMatrix Φ) 0
    change (vecPos fun r ↦ ∑ r₀, cb1.coeffX_L 0 r₀ r) ⬝ᵥ witnessBox2.lo +
        (vecNeg fun r ↦ ∑ r₀, cb1.coeffX_L 0 r₀ r) ⬝ᵥ witnessBox2.hi +
        ∑ r, cb1.coeffBias_L 0 r = -10
    simp only [cb1, (hcb _ _).2.1, (hcb _ 0).2.2, hsum0, hsum1,
      (hstep_r _ _).1, (hstep_r _ _).2, (hstep_r1 _).1, (hstep_r1 _).2,
      hstep_b0.1, hstep_b0.2, hstep_b1.1, hstep_b1.2, hw0, hw1,
      dotProduct, vecPos_def, vecNeg_def, NumericalAnalysis.posPart_def,
      NumericalAnalysis.negPart_def]
    norm_num [Finset.sum_const_zero]
  have hhi_eq : (secondDerivEndToEndBox Φ witnessBox2 P rel1 rel2
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0).hi 0 = 10 := by
    rw [secondDerivEndToEndBox_def, secondDerivEndToEndBound_def]
    rw [← secondDerivGlobalBox_def Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂]
    rw [secondDerivGlobalBox_hi_coordSum Φ witnessBox2 P z1B jacB rel2
        η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ hpos_dim hasDerivAt_tanh_one_sub_sq hasDerivAt_deriv_tanh
        hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ 0
        (fun k hk ↦ (firstDerivHiddenBound_sound Φ witnessBox2 P rel1 η₁ ζ₁ hη₁ hζ₁ 0 k hk).1)
        (fun k _ j ↦ layerJacobianBound_sound Φ P rel1 k j) 0]
    let cb1 := hybridBackpropReadoutAvg 1 Φ.dimAt
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂)
      (outputWeightMatrix Φ)
    have hcb := hybridBackpropReadoutAvg_one_hi2 Φ.dimAt
      (secondDerivLayerStep Φ witnessBox2 P z1B jacB rel2 η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂)
      (outputWeightMatrix Φ) 0
    change (vecPos fun r ↦ ∑ r₀, cb1.coeffX_U 0 r₀ r) ⬝ᵥ witnessBox2.hi +
        (vecNeg fun r ↦ ∑ r₀, cb1.coeffX_U 0 r₀ r) ⬝ᵥ witnessBox2.lo +
        ∑ r, cb1.coeffBias_U 0 r = 10
    simp only [cb1, (hcb _ _).2.1, (hcb _ 0).2.2, hsum0, hsum1,
      (hstep_r _ _).1, (hstep_r _ _).2, (hstep_r1 _).1, (hstep_r1 _).2,
      hstep_b0.1, hstep_b0.2, hstep_b1.1, hstep_b1.2, hw0, hw1,
      dotProduct, vecPos_def, vecNeg_def, NumericalAnalysis.posPart_def,
      NumericalAnalysis.negPart_def]
    norm_num [Finset.sum_const_zero]
  refine ⟨Φ, witnessBox2, P, rel1, rel2, η₁, ζ₁, η₂, γ₂, ζ₂, δ₂, ρ₂, τ₂, 0, 0,
    rfl, rfl, rfl, hpos_dim, rfl, rfl, hη₁, hζ₁, hη₂, hγ₂, hζ₂, hδ₂, hρ₂, hτ₂,
    hsound, hbox, ?_, ?_, ?_⟩
  · rw [hlo_eq, hval0]
    have ht1_lt : Real.tanh 1 < 1 := Real.tanh_lt_one 1
    have ht1_pos : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
    have hs_pos : 0 < 1 - Real.tanh 1 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hs_le : 1 - Real.tanh 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh 1)]
    have hprod_lt : Real.tanh 1 * (1 - Real.tanh 1 ^ 2) < 1 := by
      calc Real.tanh 1 * (1 - Real.tanh 1 ^ 2) ≤ Real.tanh 1 * 1 :=
            mul_le_mul_of_nonneg_left hs_le ht1_pos.le
        _ < 1 := by linarith
    linarith
  · rw [hval0]
    have ht1_pos : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono zero_lt_one
    have hs_pos : 0 < 1 - Real.tanh 1 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hprod_pos : 0 < Real.tanh 1 * (1 - Real.tanh 1 ^ 2) := mul_pos ht1_pos hs_pos
    linarith
  · rw [hhi_eq]; norm_num

private def crownWitness2L1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1 / 2, 1 / 2], ![-1 / 2, 1 / 2]]; bias := ![3, -3]

private def crownWitness2L2 : AffineLayer 2 1 where
  weight := Matrix.of ![![1, -2]]; bias := ![1]

private abbrev crownWitness2Chain : ANNChain 2 1 :=
  ANNChain.cons crownWitness2L1 (ANNChain.single crownWitness2L2)

private abbrev crownWitness2ANN : ANN := ⟨2, 1, crownWitness2Chain⟩

/-- Joint soundness witness combining CROWN pre-activations (`PreActivationBounds.ofCrownTanh`),
Table 2 first-derivative relaxations (`tanhDerivRelaxation`), Table 3 second-derivative
relaxations (`tanhSecondDerivRelaxation`), Theorem 1, and Theorem 2 on a single `2 → 2 → 1`
`Real.tanh` network over `[-1, 1]^2`. -/
theorem exists_secondDeriv_crown_table23_witness :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim) (P : PreActivationBounds Φ Real.tanh {x | B.mem x})
      (rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (deriv Real.tanh) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
        LinearRelaxation (iteratedDeriv 2 Real.tanh)
          ((P.boxBounds k).lo j) ((P.boxBounds k).hi j))
      (η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ)
      (ρ₂ τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ)
      (i₀ : Fin Φ.inDim) (j₀ : Fin Φ.outDim),
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧ i₀.1 = 0 ∧ j₀.1 = 0 ∧
      P = PreActivationBounds.ofCrownTanh Φ B ∧
      (∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1) ∧
      (firstDerivBound Φ B P rel1 η₁ ζ₁ i₀).IsSoundOn
        (partialDeriv i₀ (Φ.realize Real.tanh)) {x | B.mem x} ∧
      (secondDerivEndToEndBound Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).IsSoundOn
        (partialDeriv2 i₀ (Φ.realize Real.tanh)) {x | B.mem x} ∧
      (∀ x : Fin Φ.inDim → ℝ, B.mem x →
        (secondDerivEndToEndBox Φ B P rel1 rel2 η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ i₀).mem
          (partialDeriv2 i₀ (Φ.realize Real.tanh) x)) ∧
      partialDeriv2 i₀ (Φ.realize Real.tanh) 0 j₀ ≠ 0 := by
  let Φ : ANN := crownWitness2ANN
  let P := PreActivationBounds.ofCrownTanh Φ witnessBox2
  let rel1 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (deriv Real.tanh) ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ tanhDerivRelaxation (1 / 2) (by norm_num) (by norm_num)
      ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) ((P.boxBounds k).le j)
  let rel2 : ∀ (k : ℕ) (j : Fin (Φ.dimAt (k + 1))),
      LinearRelaxation (iteratedDeriv 2 Real.tanh)
        ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) :=
    fun k j ↦ tanhSecondDerivRelaxation (1 / 2) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num)
      ((P.boxBounds k).lo j) ((P.boxBounds k).hi j) ((P.boxBounds k).le j)
  let η₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ζ₁ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let η₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let γ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ζ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let δ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → Fin (Φ.dimAt k) → ℝ := fun _ _ _ ↦ 1 / 2
  let ρ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ := fun _ _ ↦ 1 / 2
  let τ₂ : ∀ k : ℕ, Fin (Φ.dimAt (k + 1)) → ℝ := fun _ _ ↦ 1 / 2
  have hη₁ : ∀ k j n, η₁ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [η₁]
  have hζ₁ : ∀ k j n, ζ₁ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [ζ₁]
  have hη₂ : ∀ k j n, η₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [η₂]
  have hγ₂ : ∀ k j n, γ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [γ₂]
  have hζ₂ : ∀ k j n, ζ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [ζ₂]
  have hδ₂ : ∀ k j n, δ₂ k j n ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ by norm_num [δ₂]
  have hρ₂ : ∀ k j, ρ₂ k j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [ρ₂]
  have hτ₂ : ∀ k j, τ₂ k j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num [τ₂]
  have hσ' : ∀ y : ℝ, HasDerivAt Real.tanh (deriv Real.tanh y) y := fun y ↦
    (Real.hasDerivAt_tanh y).congr_deriv (by rw [Real.deriv_tanh])
  have hσ'' : ∀ y : ℝ, HasDerivAt (deriv Real.tanh) (iteratedDeriv 2 Real.tanh y) y := fun y ↦ by
    have heq : deriv Real.tanh = fun t ↦ 1 - Real.tanh t ^ 2 :=
      funext fun t ↦ by rw [Real.deriv_tanh, Real.one_sub_tanh_sq]
    rw [heq]
    convert hasDerivAt_deriv_tanh y using 1
    rw [iteratedDeriv_two_tanh_eq]
  have hw0 : crownWitness2L1.weight *ᵥ Pi.single 0 1 = ![1 / 2, -1 / 2] := by
    ext j; fin_cases j <;> simp [crownWitness2L1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : partialDeriv2 0 (Φ.realize Real.tanh) 0 0 ≠ 0 := by
    have hpd2 := congrFun (partialDeriv2_realize_eq' crownWitness2ANN hσ' hσ'' 0 0) 0
    have hsucc := secondDerivPost_succ crownWitness2ANN Real.tanh (deriv Real.tanh)
      (iteratedDeriv 2 Real.tanh) 0 (by decide : 0 + 1 < crownWitness2ANN.length) 0
    rw [secondDerivOut_def] at hpd2
    have hpd2' : partialDeriv2 0 (crownWitness2ANN.realize Real.tanh) 0 0 =
        (crownWitness2L2.weight *ᵥ
          secondDerivPost crownWitness2ANN Real.tanh (deriv Real.tanh)
            (iteratedDeriv 2 Real.tanh) 0 (0 + 1) 0) 0 := hpd2
    rw [hsucc, firstDerivPost_zero, secondDerivPost_zero, Matrix.mulVec_zero,
      ANN.preAct_zero] at hpd2'
    simp only [Pi.zero_apply, mul_zero, add_zero] at hpd2'
    have hpd2'' : partialDeriv2 0 (crownWitness2ANN.realize Real.tanh) 0 0 =
        (crownWitness2L2.weight *ᵥ fun j : Fin 2 ↦
          iteratedDeriv 2 Real.tanh (crownWitness2L1.eval 0 j) *
            (crownWitness2L1.weight *ᵥ Pi.single 0 1) j ^ 2) 0 := hpd2'
    rw [hw0] at hpd2''
    simp only [Matrix.mulVec, dotProduct, crownWitness2L2, crownWitness2L1,
      AffineLayer.eval_apply, Matrix.of_apply, Matrix.cons_val_zero, Fin.sum_univ_two,
      Matrix.cons_val_one, iteratedDeriv_two_tanh_eq, Pi.zero_apply] at hpd2''
    change partialDeriv2 0 (crownWitness2ANN.realize Real.tanh) 0 0 ≠ 0
    rw [hpd2'', show (-1 / 2 : ℝ) * 0 + 1 / 2 * 0 + -3 = -(3 : ℝ) by norm_num, Real.tanh_neg]
    have ht3_pos : 0 < Real.tanh 3 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 3)
    have hs_pos : 0 < 1 - Real.tanh 3 ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    have hprod_pos : 0 < Real.tanh 3 * (1 - Real.tanh 3 ^ 2) := mul_pos ht3_pos hs_pos
    intro hzero
    linarith
  refine ⟨Φ, witnessBox2, P, rel1, rel2, η₁, ζ₁, η₂, γ₂, ζ₂, δ₂, ρ₂, τ₂, 0, 0,
    rfl, rfl, rfl, by simp [Φ, crownWitness2ANN, crownWitness2Chain], rfl, rfl, rfl,
    hη₁, hζ₁, hη₂, hγ₂, hζ₂, hδ₂, hρ₂, hτ₂,
    firstDerivBound_sound Φ witnessBox2 P rel1 η₁ ζ₁ hσ' hη₁ hζ₁ 0,
    secondDerivEndToEndBound_sound Φ witnessBox2 P rel1 rel2
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0 hσ' hσ'' hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂,
    fun _ hx ↦ secondDerivEndToEndBox_sound Φ witnessBox2 P rel1 rel2
      η₁ ζ₁ η₂ γ₂ ζ₂ δ₂ ρ₂ τ₂ 0 hσ' hσ'' hη₁ hζ₁ hη₂ hγ₂ hζ₂ hδ₂ hρ₂ hτ₂ hx,
    hne⟩

end

end Papers.arxiv_2305_10157
