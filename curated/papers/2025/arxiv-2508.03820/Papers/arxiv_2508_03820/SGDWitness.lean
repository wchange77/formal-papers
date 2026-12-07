/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import PaperLib.Optimization.Compression.Unbiased
public import Papers.arxiv_2508_03820.GaussianProjection
public import Papers.arxiv_2508_03820.SGD

import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint Non-Vacuity Witness for `Bernoulli-LoRA-SGD`

Constructs an explicit non-degenerate joint probability space, filtration, rank-`1` random sketch
process (`m = n = 2`, `r = 1`, `p = 1/2`), stochastic gradient oracle (`A₁ = B₁ = C₁ = 1`), and
`1`-smooth `1`-Polyak–Łojasiewicz quadratic objective `f W = ‖W‖ ^ 2 / 2` on `Measure.infinitePi`,
instantiating both `sgd_non_cvx` (`\label{th:B_LoRA_SGD}`) and `sgd_pl`
(`\label{th:B_LORA_SGD_PL}`).

## Source correspondence

Joint intended-domain non-vacuity check for Theorems `\label{th:B_LoRA_SGD}` and
`\label{th:B_LORA_SGD_PL}` of `arXiv_p-lora.tex`
(`arXiv:2508.03820v1`).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section SGDWitness

open scoped Matrix.Norms.Frobenius

/-- Two-valued rank-`1` left sketch matrix `wLeftB true = e_0`, `wLeftB false = e_1`. -/
def wLeftB (b : Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  if b then Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  else Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1

/-- Two-valued rank-`1` right sketch matrix `wRightA true = e_0ᵀ`, `wRightA false = e_1ᵀ`. -/
def wRightA (b : Bool) : Matrix (Fin 1) (Fin 2) ℝ :=
  if b then Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  else Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 1

private lemma leftProj_wLeftB_true :
    leftProj (wLeftB true) = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
  have hgram : (wLeftB true)ᵀ * wLeftB true = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [wLeftB, Matrix.mul_apply]
  have hpinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  rw [leftProj_def, hgram, hpinv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wLeftB, Matrix.mul_apply]

private lemma leftProj_wLeftB_false :
    leftProj (wLeftB false) = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0 := by
  have hgram : (wLeftB false)ᵀ * wLeftB false = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [wLeftB, Matrix.mul_apply]
  have hpinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  rw [leftProj_def, hgram, hpinv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wLeftB, Matrix.mul_apply]

private lemma rightProj_wRightA_true :
    rightProj (wRightA true) = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
  have hgram : wRightA true * (wRightA true)ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [wRightA, Matrix.mul_apply]
  have hpinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  rw [rightProj_def, hgram, hpinv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wRightA, Matrix.mul_apply]

private lemma rightProj_wRightA_false :
    rightProj (wRightA false) = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0 := by
  have hgram : wRightA false * (wRightA false)ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [wRightA, Matrix.mul_apply]
  have hpinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ)).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  rw [rightProj_def, hgram, hpinv, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wRightA, Matrix.mul_apply]

private lemma fairCoinMeasure_eq_bernoulliBoolMeasure :
    Optimization.fairCoinMeasure =
      bernoulliBoolMeasure (2⁻¹ : ℝ) (by norm_num) (by norm_num) := by
  rw [← Measure.map_id (μ := Optimization.fairCoinMeasure)]
  refine map_eq_bernoulliBoolMeasure_of_real_eq (P := Optimization.fairCoinMeasure) (c := id)
    measurable_id (p := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) ?_
  have hset : {ω : Bool | id ω = true} = ({true} : Set Bool) := by ext b; simp
  rw [hset, measureReal_def, Optimization.fairCoinMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton true),
    Measure.dirac_apply' false (measurableSet_singleton true), Set.indicator_of_notMem (by simp),
    mul_one, mul_zero, add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- Rank-`1` unit coordinate matrix `E_{00} ∈ ℝ^{2 × 2}`. -/
def wE0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0

private lemma norm_sq_wE0 : ‖wE0‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Fin.sum_univ_two, wE0, Matrix.of_apply]
  norm_num

/-- Unbiased stochastic gradient oracle `W ∓ E_{00}` with variance `σ² = 1` (`A₁ = B₁ = C₁ = 1`). -/
def wGradOracle (ξ : Bool) (W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ξ then W - wE0 else W + wE0

private lemma measurable_wGradOracle : Measurable (Function.uncurry wGradOracle) := by
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
  · refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).sub measurable_const
  · refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).add measurable_const

private lemma wGradOracle_abc :
    ExpectedSmoothnessABC Optimization.fairCoinMeasure
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖W‖ ^ 2 / 2) id 0 1 1 1 wGradOracle := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun W ↦ ?_⟩
  have hmem : MatMemLpTwo (fun ξ ↦ wGradOracle ξ W) Optimization.fairCoinMeasure := fun i j ↦ by
    refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (max ‖(W - wE0) i j‖ ‖(W + wE0) i j‖) (ae_of_all _ fun ξ ↦ ?_)
    cases ξ <;> simp [wGradOracle]
  have hunb : matIntegral (fun ξ ↦ wGradOracle ξ W) Optimization.fairCoinMeasure = W := by
    ext i j
    rw [matIntegral_apply, Optimization.integral_fairCoinMeasure]
    simp [wGradOracle, smul_eq_mul]
    ring
  have hvar : ∫ ξ : Bool, ‖wGradOracle ξ W‖ ^ 2 ∂Optimization.fairCoinMeasure = ‖W‖ ^ 2 + 1 := by
    rw [Optimization.integral_fairCoinMeasure]
    simp only [wGradOracle, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    have hadd := norm_add_sq_real W wE0
    have hsub := norm_sub_sq_real W wE0
    have h1 := norm_sq_wE0
    linarith
  refine ⟨hmem, hunb, ?_⟩
  rw [hvar, sub_zero, id_eq]
  have hnn : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
  linarith

/-- Sample space for the joint non-vacuity witness of `Bernoulli-LoRA-SGD`: four i.i.d. fair
coins per iteration `(c_t, B_t, A_t, ξ_t)`. -/
abbrev SGDWitnessΩ : Type := (ℕ × Fin 4) → Bool

/-- Product fair-coin probability measure on `SGDWitnessΩ`. -/
def sgdWitnessMeasure : Measure SGDWitnessΩ :=
  Measure.infinitePi fun _ : ℕ × Fin 4 ↦ Optimization.fairCoinMeasure

/-- Product probability measure instance for `sgdWitnessMeasure`. -/
instance instIsProbabilityMeasure_sgdWitness : IsProbabilityMeasure sgdWitnessMeasure := by
  rw [sgdWitnessMeasure]
  infer_instance

/-- Filtration generated by coordinates strictly before step `t` on `SGDWitnessΩ`. -/
@[instance_reducible]
def wFiltration (t : ℕ) : MeasurableSpace SGDWitnessΩ :=
  MeasurableSpace.pi.comap ({k : ℕ × Fin 4 | k.1 < t} : Set (ℕ × Fin 4)).domRestrict

/-- Stochastic gradient iterate sequence for `sgd_non_cvx_and_pl_joint_witness`. -/
def wIter (γ : ℝ) : ℕ → SGDWitnessΩ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => wE0
  | t + 1, ω =>
      bernoulliLoraStep γ (wIter γ t ω) (ω (t, 0)) (wLeftB (ω (t, 1))) (wRightA (ω (t, 2)))
        (wGradOracle (ω (t, 3)) (wIter γ t ω))

private lemma wIter_measurable (γ : ℝ) (t : ℕ) :
    Measurable[wFiltration t] (wIter γ t) := by
  suffices h : ∃ φ : ({k : ℕ × Fin 4 | k.1 < t} → Bool) → Matrix (Fin 2) (Fin 2) ℝ,
      Measurable φ ∧ wIter γ t = fun ω ↦ φ (({k : ℕ × Fin 4 | k.1 < t} : Set _).domRestrict ω) by
    rcases h with ⟨φ, hφ, heq⟩
    rw [heq]
    exact hφ.comp (@comap_measurable SGDWitnessΩ ({k : ℕ × Fin 4 | k.1 < t} → Bool)
      MeasurableSpace.pi ({k : ℕ × Fin 4 | k.1 < t} : Set _).domRestrict)
  induction t with
  | zero =>
    exact ⟨fun _ ↦ wE0, measurable_const, rfl⟩
  | succ t ih =>
    rcases ih with ⟨φt, hφt, heqt⟩
    let prev : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → ({k : ℕ × Fin 4 | k.1 < t} → Bool) :=
      fun y k ↦ y ⟨k.1, Nat.lt_succ_of_lt k.2⟩
    have hprev_m : Measurable prev := measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : {k : ℕ × Fin 4 | k.1 < t + 1})
    let c₀ : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → Bool :=
      fun y ↦ y ⟨(t, 0), Nat.lt_succ_self t⟩
    let b₀ : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun y ↦ wLeftB (y ⟨(t, 1), Nat.lt_succ_self t⟩)
    let a₀ : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → Matrix (Fin 1) (Fin 2) ℝ :=
      fun y ↦ wRightA (y ⟨(t, 2), Nat.lt_succ_self t⟩)
    let ξ₀ : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → Bool :=
      fun y ↦ y ⟨(t, 3), Nat.lt_succ_self t⟩
    let φsucc : ({k : ℕ × Fin 4 | k.1 < t + 1} → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ bernoulliLoraStep γ (φt (prev y)) (c₀ y) (b₀ y) (a₀ y)
        (wGradOracle (ξ₀ y) (φt (prev y)))
    have hW_prev : Measurable (fun y ↦ φt (prev y)) := hφt.comp hprev_m
    have hc_m : Measurable c₀ := measurable_pi_apply _
    have hξ_m : Measurable ξ₀ := measurable_pi_apply _
    have hb_m : Measurable b₀ :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const
    have ha_m : Measurable a₀ :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const
    have hg_m : Measurable (fun y ↦ wGradOracle (ξ₀ y) (φt (prev y))) :=
      measurable_wGradOracle.comp (hξ_m.prodMk hW_prev)
    have hφsucc_m : Measurable φsucc :=
      (measurable_bernoulliLoraStep γ).comp
        (hW_prev.prodMk ((hc_m.prodMk (hb_m.prodMk ha_m)).prodMk hg_m))
    refine ⟨φsucc, hφsucc_m, ?_⟩
    funext ω
    have hprev_eq : prev (({k : ℕ × Fin 4 | k.1 < t + 1} : Set _).domRestrict ω) =
        ({k : ℕ × Fin 4 | k.1 < t} : Set _).domRestrict ω := rfl
    simp only [φsucc, wIter, heqt, hprev_eq, c₀, b₀, a₀, ξ₀, Set.domRestrict_apply]

/-- Joint intended-domain non-vacuity witness instantiating both `sgd_non_cvx`
(`\label{th:B_LoRA_SGD}`) and `sgd_pl` (`\label{th:B_LORA_SGD_PL}`) on `2 × 2` matrices with
rank `1`, `p = 1/2`, `f W = ‖W‖ ^ 2 / 2`, `L = 1`, `μ = 1`, `A₁ = B₁ = C₁ = 1`, and
`W 0 = wE0 ≠ 0`. -/
theorem sgd_non_cvx_and_pl_joint_witness :
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ ‖W‖ ^ 2 / 2
    let grad : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
    let HbarB : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
    let HbarA : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
    let W := wIter (4⁻¹ : ℝ)
    ∃ (hHB : HbarB.IsHermitian) (hHA : HbarA.IsHermitian),
      0 < lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA ∧
      (∫ x : ℕ × SGDWitnessΩ, ‖grad (W x.1 x.2)‖ ^ 2
          ∂((weightedIndexMeasure 2 (sgdWeight ((4⁻¹ : ℝ) ^ 2 * 1 * 1 *
            lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA) 1)).prod sgdWitnessMeasure) ≤
        6 * (∫ ω, (f (W 0 ω) - 0) ∂sgdWitnessMeasure) /
            ((4⁻¹ : ℝ) * lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA * 2) +
          (4⁻¹ : ℝ) * 1 * 1 *
            (lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA /
              lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA)) ∧
      (∫ ω, (f (W 3 ω) - 0) ∂sgdWitnessMeasure ≤
        (1 - (1 / 2) * (4⁻¹ : ℝ) * 1 * lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA) ^ 3 *
            (∫ ω, (f (W 0 ω) - 0) ∂sgdWitnessMeasure) +
          ((4⁻¹ : ℝ) * 1 * 1 / 1) *
            (lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA /
              lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA)) := by
  dsimp only
  let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ ‖W‖ ^ 2 / 2
  let grad : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
  let HbarB : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
  let HbarA : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
  have hHB : HbarB.IsHermitian :=
    Matrix.IsHermitian.smul Matrix.isHermitian_one (isSelfAdjoint_iff.mpr rfl)
  have hHA : HbarA.IsHermitian :=
    Matrix.IsHermitian.smul Matrix.isHermitian_one (isSelfAdjoint_iff.mpr rfl)
  have hminB : matMinEig HbarB hHB = 2⁻¹ := matMinEig_smul_one (2⁻¹ : ℝ) hHB
  have hmaxB : matMaxEig HbarB hHB = 2⁻¹ := matMaxEig_smul_one (2⁻¹ : ℝ) hHB
  have hlamMin : lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA = 2⁻¹ := by
    rw [lambdaMinP_def, hminB]; norm_num
  have hlamMax : lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA = 2⁻¹ := by
    rw [lambdaMaxP_def, hmaxB]; norm_num
  have hsmooth : TauCeti.HasLipschitzGrad 1 f grad := TauCeti.hasLipschitzGrad_half_norm_sq
  have hpl : TauCeti.IsPolyakLojasiewicz 1 0 f grad :=
    ⟨one_pos, fun W ↦ ⟨by dsimp [f]; positivity, by simp only [f, grad, id_eq]; linarith⟩⟩
  have hmℱ : ∀ t : ℕ, wFiltration t ≤ MeasurableSpace.pi := fun t ↦
    (Set.measurable_restrict ({k : ℕ × Fin 4 | k.1 < t} : Set (ℕ × Fin 4))).comap_le
  let γ : ℝ := 4⁻¹
  let W := wIter γ
  let c : ℕ → SGDWitnessΩ → Bool := fun t ω ↦ ω (t, 0)
  let B : ℕ → SGDWitnessΩ → Matrix (Fin 2) (Fin 1) ℝ := fun t ω ↦ wLeftB (ω (t, 1))
  let A : ℕ → SGDWitnessΩ → Matrix (Fin 1) (Fin 2) ℝ := fun t ω ↦ wRightA (ω (t, 2))
  let ξ : ℕ → SGDWitnessΩ → Bool := fun t ω ↦ ω (t, 3)
  have hc : ∀ t, Measurable (c t) := fun t ↦ measurable_pi_apply (t, 0)
  have hB : ∀ t, Measurable (B t) := fun t ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply (t, 1)) measurable_const)
      measurable_const measurable_const
  have hA : ∀ t, Measurable (A t) := fun t ↦
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply (t, 2)) measurable_const)
      measurable_const measurable_const
  have hξ : ∀ t, Measurable (ξ t) := fun t ↦ measurable_pi_apply (t, 3)
  have hW0_lp : MatMemLpTwo (W 0) sgdWitnessMeasure := fun i j ↦ memLp_const _
  have hpc : ∀ t, sgdWitnessMeasure.map (c t) =
      bernoulliBoolMeasure (2⁻¹ : ℝ) (by norm_num) (by norm_num) := fun t ↦ by
    rw [sgdWitnessMeasure, Measure.infinitePi_map_eval, fairCoinMeasure_eq_bernoulliBoolMeasure]
  have hp_ξ : ∀ t, sgdWitnessMeasure.map (ξ t) = Optimization.fairCoinMeasure := fun t ↦ by
    rw [sgdWitnessMeasure, Measure.infinitePi_map_eval]
  have habc : ∀ t, ExpectedSmoothnessABC (sgdWitnessMeasure.map (ξ t))
      f grad 0 1 1 1 wGradOracle := fun t ↦ by
    rw [hp_ξ t]; exact wGradOracle_abc
  have hEvalIndep : iIndepFun (fun k (ω : SGDWitnessΩ) ↦ ω k) sgdWitnessMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hcB : ∀ t, IndepFun (c t) (B t) sgdWitnessMeasure := fun t ↦ by
    have h01 := hEvalIndep.indepFun
      (fun h ↦ by simp at h : ((t, (0 : Fin 4)) : ℕ × Fin 4) ≠ (t, 1))
    have hwB : Measurable wLeftB :=
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const
    exact h01.comp measurable_id hwB
  have hcA : ∀ t, IndepFun (c t) (A t) sgdWitnessMeasure := fun t ↦ by
    have h02 := hEvalIndep.indepFun
      (fun h ↦ by simp at h : ((t, (0 : Fin 4)) : ℕ × Fin 4) ≠ (t, 2))
    have hwA : Measurable wRightA :=
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const
    exact h02.comp measurable_id hwA
  have hHB_eq : ∀ t, matIntegral (fun ω ↦ leftProj (B t ω)) sgdWitnessMeasure = HbarB := fun t ↦ by
    ext i j
    rw [matIntegral_apply]
    have hmap : sgdWitnessMeasure.map (fun ω : SGDWitnessΩ ↦ ω (t, 1)) =
        Optimization.fairCoinMeasure := by
      rw [sgdWitnessMeasure, Measure.infinitePi_map_eval]
    have hm_f : Measurable (fun b : Bool ↦ leftProj (wLeftB b) i j) := measurable_of_countable _
    have hm_pi : Measurable (fun ω : SGDWitnessΩ ↦ ω (t, 1)) :=
      measurable_pi_apply ((t, 1) : ℕ × Fin 4)
    have him : ∫ ω : SGDWitnessΩ, leftProj (B t ω) i j ∂sgdWitnessMeasure =
        ∫ b : Bool, leftProj (wLeftB b) i j ∂(sgdWitnessMeasure.map (fun ω ↦ ω (t, 1))) :=
      (integral_map hm_pi.aemeasurable hm_f.stronglyMeasurable.aestronglyMeasurable).symm
    change ∫ ω : SGDWitnessΩ, leftProj (B t ω) i j ∂sgdWitnessMeasure = HbarB i j
    rw [him, hmap, Optimization.integral_fairCoinMeasure, leftProj_wLeftB_true,
      leftProj_wLeftB_false]
    fin_cases i <;> fin_cases j <;> simp [HbarB]
  have hHA_eq : ∀ t, matIntegral (fun ω ↦ rightProj (A t ω)) sgdWitnessMeasure = HbarA := fun t ↦ by
    ext i j
    rw [matIntegral_apply]
    have hmap : sgdWitnessMeasure.map (fun ω : SGDWitnessΩ ↦ ω (t, 2)) =
        Optimization.fairCoinMeasure := by
      rw [sgdWitnessMeasure, Measure.infinitePi_map_eval]
    have hm_f : Measurable (fun b : Bool ↦ rightProj (wRightA b) i j) :=
      measurable_of_countable _
    have hm_pi : Measurable (fun ω : SGDWitnessΩ ↦ ω (t, 2)) :=
      measurable_pi_apply ((t, 2) : ℕ × Fin 4)
    have him : ∫ ω : SGDWitnessΩ, rightProj (A t ω) i j ∂sgdWitnessMeasure =
        ∫ b : Bool, rightProj (wRightA b) i j ∂(sgdWitnessMeasure.map (fun ω ↦ ω (t, 2))) :=
      (integral_map hm_pi.aemeasurable hm_f.stronglyMeasurable.aestronglyMeasurable).symm
    change ∫ ω : SGDWitnessΩ, rightProj (A t ω) i j ∂sgdWitnessMeasure = HbarA i j
    rw [him, hmap, Optimization.integral_fairCoinMeasure, rightProj_wRightA_true,
      rightProj_wRightA_false]
    fin_cases i <;> fin_cases j <;> simp [HbarA]
  have hind_sketch_ξ : ∀ t, IndepFun (fun ω ↦ (c t ω, B t ω, A t ω)) (ξ t) sgdWitnessMeasure :=
      fun t ↦ by
    let U : Set (ℕ × Fin 4) := {(t, 0), (t, 1), (t, 2)}
    let V : Set (ℕ × Fin 4) := {(t, 3)}
    have hUV : Disjoint U V := by
      rw [Set.disjoint_left]
      intro k hkU hkV
      simp only [U, V, Set.mem_insert_iff, Set.mem_singleton_iff] at hkU hkV
      rcases hkV with rfl
      rcases hkU with h | h | h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
    have hindUV := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ × Fin 4 ↦ Optimization.fairCoinMeasure) hUV
    change IndepFun (U.domRestrict) (V.domRestrict) sgdWitnessMeasure at hindUV
    let ψU : (U → Bool) → Bool × Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ :=
      fun y ↦ (y ⟨(t, 0), by simp [U]⟩, wLeftB (y ⟨(t, 1), by simp [U]⟩),
        wRightA (y ⟨(t, 2), by simp [U]⟩))
    let ψV : (V → Bool) → Bool := fun y ↦ y ⟨(t, 3), by simp [V]⟩
    have hψU : Measurable ψU := by
      refine (measurable_pi_apply _).prodMk ((Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const).prodMk (Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const))
    have hψV : Measurable ψV := measurable_pi_apply _
    exact hindUV.comp hψU hψV
  have hind_joint : ∀ t, Indep (MeasurableSpace.comap
      (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance) (wFiltration t)
      sgdWitnessMeasure := fun t ↦ by
    let S : Set (ℕ × Fin 4) := {k | k.1 < t}
    let Tset : Set (ℕ × Fin 4) := {k | k.1 = t}
    have hST : Disjoint Tset S := by
      rw [Set.disjoint_left]
      intro k hkT hkS
      exact Nat.ne_of_lt hkS hkT
    have hindTS := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ × Fin 4 ↦ Optimization.fairCoinMeasure) hST
    change Indep (MeasurableSpace.pi.comap Tset.domRestrict) (wFiltration t) sgdWitnessMeasure
      at hindTS
    let ψ : (Tset → Bool) →
        (Bool × Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ) × Bool :=
      fun y ↦ ((y ⟨(t, 0), rfl⟩, wLeftB (y ⟨(t, 1), rfl⟩), wRightA (y ⟨(t, 2), rfl⟩)),
        y ⟨(t, 3), rfl⟩)
    have hψ : Measurable ψ :=
      ((measurable_pi_apply _).prodMk ((Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const).prodMk (Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        measurable_const measurable_const))).prodMk (measurable_pi_apply _)
    have hle : MeasurableSpace.comap (fun ω ↦ ((c t ω, B t ω, A t ω), ξ t ω)) inferInstance ≤
        MeasurableSpace.pi.comap Tset.domRestrict := by
      have heq : (fun ω : SGDWitnessΩ ↦ ((c t ω, B t ω, A t ω), ξ t ω)) =
          ψ ∘ Tset.domRestrict := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_left hindTS hle
  have hlam : 0 < lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA := by rw [hlamMin]; norm_num
  have hγ_noncvx : γ ≤ min (1 / √(1 * 1 * lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA * (2 : ℕ)))
      ((1 / (1 * 1)) * (lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA /
        lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA)⁻¹) := by
    rw [hlamMin, hlamMax]
    norm_num [γ]
  have hγ_pl : γ ≤ min (1 * lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA /
      (2 * 1 * 1 * lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA))
      (min (2 / (1 * lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA))
        ((1 / (1 * 1)) * (lambdaMaxP (2⁻¹ : ℝ) HbarB hHB HbarA hHA /
          lambdaMinP (2⁻¹ : ℝ) HbarB hHB HbarA hHA)⁻¹)) := by
    rw [hlamMin, hlamMax]
    norm_num [γ]
  have hnoncvx := sgd_non_cvx hmℱ hsmooth hpl.le_apply one_pos one_pos one_pos
    (wIter_measurable γ) hW0_lp hc hB hA (by norm_num) (by norm_num) hpc hcB hcA
    hHB hHA hHB_eq hHA_eq hξ measurable_wGradOracle habc hind_sketch_ξ hind_joint
    (fun _ _ ↦ rfl) (T := 2) (by decide) hlam (by norm_num) hγ_noncvx (wneg1 := 1) one_pos
  have hpl_rate := sgd_pl hmℱ hsmooth hpl one_pos one_pos one_pos
    (wIter_measurable γ) hW0_lp hc hB hA (by norm_num) (by norm_num) hpc hcB hcA
    hHB hHA hHB_eq hHA_eq hξ measurable_wGradOracle habc hind_sketch_ξ hind_joint
    (fun _ _ ↦ rfl) hlam (by norm_num) hγ_pl 3
  exact ⟨hHB, hHA, hlam, hnoncvx, hpl_rate⟩

end SGDWitness

end Papers.arxiv_2508_03820
