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

public import Papers.arxiv_2508_03820.EF21
public import Papers.arxiv_2508_03820.GaussianProjection
public import Papers.arxiv_2508_03820.MARINA
public import Papers.arxiv_2508_03820.PAGE
public import Papers.arxiv_2508_03820.QGD

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples for Confirmed Discrepancies in `arXiv:2508.03820v1`

Provides self-contained, machine-checked counterexamples on genuine canonical carriers
(`Matrix (Fin 2) (Fin 2) ℝ`, `Measure.infinitePi`, `TauCeti.HasLipschitzGrad`,
`TauCeti.IsPolyakLojasiewicz`, `Optimization.IsUnbiasedCompressor`,
`Optimization.IsContractiveCompressor`) satisfying every standing and local assumption of
`arXiv:2508.03820v1` for each of the four discrepancies documented in
`README.md#formalization-notes`:

1. **`erratum_page_non_cvx_app_b5`** (Appendix C.4, `arXiv_p-lora.tex` line 1788):
   disproves the Appendix display printing `+ q * ‖G⁰ - ∇f(W⁰)‖_F^2 / T * (λ_max^p / λ_min^p)`
   instead of `+ ‖G⁰ - ∇f(W⁰)‖_F^2 / (q * T) * (λ_max^p / λ_min^p)` (which is printed in Main
   Theorem `\label{th:B_LoRA_PAGE}` line 426 and Table 1 line 152 and proved as `page_non_cvx`).
2. **`erratum_qgd_non_cvx_missing_L`** (Main Theorem `\label{th:B_LoRA_QGD}` line 437, Appendix
   D.1 line 1955, and Table 1 line 154): disproves the non-convex variance floor
   `+ (2 γ L ω Δ* / M) * (λ_max^p / λ_min^p)` missing one factor of `L` (repaired to
   `+ (2 γ L^2 ω Δ* / M) * (λ_max^p / λ_min^p)` in `qgd_non_cvx`).
3. **`erratum_qgd_pl_missing_delta_star`** (Appendix D.1 Theorem `\label{th:B-LORA-QGD-PL}`
   line 1966 and Table 1 line 154): disproves the PL error floor
   `+ (2 γ L^2 / μ) * (ω / M) * (λ_max^p / λ_min^p)` omitting the heterogeneity factor `Δ*`
   (repaired to `+ (2 γ L^2 ω Δ* / (μ M)) * (λ_max^p / λ_min^p)` in `qgd_pl`).
4. **`erratum_ef21_pl_stepsize_sign`** (Appendix D.3 Theorem `\label{th:B-LORA-EF21-PL}` lines
   2225 and 2245): disproves the stepsize upper bound `(1 + √(1 - β)) / (2 μ λ_min^p)` (repaired
   to `(1 - √(1 - β)) / (2 μ λ_min^p)` in `ef21_pl`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section ErrataHelpers

open scoped Matrix.Norms.Frobenius

/-- Canonical rank-`1` unit coordinate matrix `E_{00} ∈ ℝ^{2 × 2}`. -/
def errE0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0

private lemma norm_sq_smul_errE0 (α : ℝ) : ‖α • errE0‖ ^ 2 = α ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_norm_sq_eq_sum]
  simp only [Fin.sum_univ_two, errE0, Matrix.of_apply]
  norm_num

/-- Full-rank identity sketch (`r = 2`, `B = 1`, `A = 1`): `leftProj 1 = 1` and `rightProj 1 = 1`,
so `projEstimator c 1 1 G = G` and `λ_min^p = λ_max^p = 1`. -/
private lemma leftProj_one_two :
    leftProj (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hpinv : (1 : Matrix (Fin 2) (Fin 2) ℝ).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  simp [leftProj_def, hpinv]

private lemma rightProj_one_two :
    rightProj (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hpinv : (1 : Matrix (Fin 2) (Fin 2) ℝ).pinv = 1 :=
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp, by simp, by simp, by simp⟩
  simp [rightProj_def, hpinv]

private lemma projEstimator_one_two (c : Bool) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    projEstimator c (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) G = G := by
  cases c <;> simp [leftProj_one_two, rightProj_one_two]

private lemma bernoulliLoraStep_one_two (γ : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (c : Bool)
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    bernoulliLoraStep γ W c (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) G =
      W - γ • G := by
  rw [bernoulliLoraStep_def, projEstimator_one_two]

private lemma matIntegral_leftProj_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    matIntegral (fun _ : Ω ↦ leftProj (1 : Matrix (Fin 2) (Fin 2) ℝ)) P = 1 := by
  ext i j
  rw [matIntegral_apply, leftProj_one_two]
  change ∫ _ : Ω, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ∂P = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [integral_const, probReal_univ, one_smul]

private lemma matIntegral_rightProj_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    matIntegral (fun _ : Ω ↦ rightProj (1 : Matrix (Fin 2) (Fin 2) ℝ)) P = 1 := by
  ext i j
  rw [matIntegral_apply, rightProj_one_two]
  change ∫ _ : Ω, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ∂P = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [integral_const, probReal_univ, one_smul]

private lemma lambdaMinMax_one_two :
    lambdaMinP (1 / 2 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 ∧
    lambdaMaxP (1 / 2 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  have hsmul1 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := one_smul _ _
  have hmin1 : matMinEig (1 : Matrix (Fin 2) (Fin 2) ℝ) hH = 1 := by
    have heq := matMinEig_smul_one (d := 2) (1 : ℝ) (hsmul1.symm ▸ hH)
    simpa [hsmul1] using heq
  have hmax1 : matMaxEig (1 : Matrix (Fin 2) (Fin 2) ℝ) hH = 1 := by
    have heq := matMaxEig_smul_one (d := 2) (1 : ℝ) (hsmul1.symm ▸ hH)
    simpa [hsmul1] using heq
  exact ⟨by rw [lambdaMinP_def, hmin1]; norm_num, by rw [lambdaMaxP_def, hmax1]; norm_num⟩

private lemma fairCoinMeasure_eq_bernoulliHalf :
    Optimization.fairCoinMeasure =
      bernoulliBoolMeasure (1 / 2 : ℝ) (by norm_num) (by norm_num) := by
  rw [← Measure.map_id (μ := Optimization.fairCoinMeasure)]
  refine map_eq_bernoulliBoolMeasure_of_real_eq (P := Optimization.fairCoinMeasure) (c := id)
    measurable_id (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) ?_
  have hset : {ω : Bool | id ω = true} = ({true} : Set Bool) := by ext b; simp
  rw [hset, measureReal_def, Optimization.fairCoinMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton true),
    Measure.dirac_apply' false (measurableSet_singleton true), Set.indicator_of_notMem (by simp),
    mul_one, mul_zero, add_zero, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- Shifted quadratic objective `f W = (L / 2) * ‖W - U‖^2` is `L`-smooth with gradient
`grad W = L • (W - U)` on any real inner product space `E`. -/
private lemma hasLipschitzGrad_shifted_quad_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : 0 ≤ L) (U : E) :
    TauCeti.HasLipschitzGrad L
      (fun W : E ↦ (L / 2) * ‖W - U‖ ^ 2)
      (fun W : E ↦ L • (W - U)) := by
  have hbase : TauCeti.HasLipschitzGrad 1 (fun V : E ↦ ‖V‖ ^ 2 / 2) id :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  refine ⟨hL, fun W ↦ ?_, fun W V ↦ ?_⟩
  · have hfn : (fun X : E ↦ (L / 2) * ‖X - U‖ ^ 2) = fun X ↦ L * (‖X - U‖ ^ 2 / 2) := by
      funext X; ring
    have h1 := hbase.hasFDerivAt (W - U)
    have hcomp := h1.comp W ((hasFDerivAt_id W).sub_const U)
    simp only [ContinuousLinearMap.comp_id, id_eq] at hcomp
    have hmul := hcomp.const_mul L
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext X
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  · have hsub : L • (W - U) - L • (V - U) = L • (W - V) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hL]

private lemma hasLipschitzGrad_congr_grad_err {L : ℝ}
    {f : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : TauCeti.HasLipschitzGrad L f g₁) (heq : ∀ W V, ⟪g₁ W, V⟫_ℝ = ⟪g₂ W, V⟫_ℝ) :
    TauCeti.HasLipschitzGrad L f g₂ :=
  (funext fun W ↦ ext_inner_right ℝ fun V ↦ heq W V) ▸ h

private lemma hasLipschitzGrad_shifted_quad {L : ℝ} (hL : 0 ≤ L)
    (U : Matrix (Fin 2) (Fin 2) ℝ) :
    TauCeti.HasLipschitzGrad L
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (L / 2) * ‖W - U‖ ^ 2)
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ L • (W - U)) :=
  hasLipschitzGrad_congr_grad_err (hasLipschitzGrad_shifted_quad_space hL U) fun W V ↦ by
    rw [real_inner_smul_left, Matrix.frobenius_inner_smul_left, conj_trivial]

/-- Fair-coin sparsifier `Q b V = if b then 2 • V else 0` is an unbiased compressor with
variance parameter `ω = 1` under `Optimization.fairCoinMeasure`. -/
def fairSparsifier (b : Bool) (V : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if b then (2 : ℝ) • V else 0

private lemma measurable_fairSparsifier : Measurable (Function.uncurry fairSparsifier) := by
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ measurable_const
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd)

private lemma isUnbiasedCompressor_fairSparsifier :
    Optimization.IsUnbiasedCompressor (matToEuclOp fairSparsifier)
      Optimization.fairCoinMeasure 1 := by
  rw [isUnbiasedCompressor_matToEuclOp_iff]
  intro W
  have hmem : MatMemLpTwo (fun b ↦ fairSparsifier b W) Optimization.fairCoinMeasure :=
    fun i j ↦ MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      ‖(2 : ℝ) • W i j‖ (ae_of_all _ fun b ↦ by cases b <;> simp [fairSparsifier])
  have hunb : matIntegral (fun b ↦ fairSparsifier b W) Optimization.fairCoinMeasure = W := by
    ext i j
    rw [matIntegral_apply, Optimization.integral_fairCoinMeasure]
    simp [fairSparsifier, smul_eq_mul]
  have hvar : ∫ b, ‖fairSparsifier b W - W‖ ^ 2 ∂Optimization.fairCoinMeasure ≤ 1 * ‖W‖ ^ 2 := by
    rw [Optimization.integral_fairCoinMeasure]
    have h2 : (2 : ℝ) • W - W = W := by ext i j; simp; ring
    simp only [fairSparsifier, ↓reduceIte, Bool.false_eq_true, h2, zero_sub, norm_neg,
      smul_eq_mul]
    linarith
  exact ⟨hmem, hunb, hvar⟩

end ErrataHelpers

/-! ### Erratum 1: Appendix C.4 `PAGE` Non-Convex Variance Factor `q / T` vs `1 / (q T)` -/

section Erratum1PAGE

open scoped Matrix.Norms.Frobenius

/-- Sample space for the Appendix C.4 `PAGE` counterexample: independent coins per `(t, 0)` and
`(t, 1)`. -/
abbrev PageErrΩ : Type := (ℕ × Fin 2) → Bool

/-- Marginal coin laws on `PageErrΩ`: fair Bernoulli(`1/2`) at `k.2 = 0`, Bernoulli(`1/10`) at
`k.2 = 1`. -/
def pageErrCoinLaw (k : ℕ × Fin 2) : Measure Bool :=
  if k.2 = 0 then Optimization.fairCoinMeasure
  else bernoulliBoolMeasure (1 / 10 : ℝ) (by norm_num) (by norm_num)

/-- Probability measure instance for `pageErrCoinLaw`. -/
instance instIsProbabilityMeasure_pageErrCoinLaw (k : ℕ × Fin 2) :
    IsProbabilityMeasure (pageErrCoinLaw k) := by
  dsimp [pageErrCoinLaw]
  split_ifs <;> infer_instance

/-- Infinite product probability measure on `PageErrΩ`. -/
def pageErrMeasure : Measure PageErrΩ :=
  Measure.infinitePi pageErrCoinLaw

/-- Product probability measure instance for `pageErrMeasure`. -/
instance instIsProbabilityMeasure_pageErr : IsProbabilityMeasure pageErrMeasure := by
  rw [pageErrMeasure]
  infer_instance

/-- Pre-step σ-algebra generated by coordinates strictly before step `t`. -/
@[instance_reducible]
def pageErrℱ (t : ℕ) : MeasurableSpace PageErrΩ :=
  MeasurableSpace.pi.comap ({k : ℕ × Fin 2 | k.1 < t} : Set (ℕ × Fin 2)).domRestrict

/-- Mid-step σ-algebra generated by coordinates before step `t` together with coin `c_t`. -/
@[instance_reducible]
def pageErr𝒢 (t : ℕ) : MeasurableSpace PageErrΩ :=
  MeasurableSpace.pi.comap
    ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} : Set (ℕ × Fin 2)).domRestrict

/-- Coupled `(W^t, G^t)` trajectory for the `PAGE` counterexample (`Erratum 1`). -/
def pageErrWG : ℕ → PageErrΩ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => (0, errE0)
  | t + 1, ω =>
      let prev := pageErrWG t ω
      let wNext := bernoulliLoraStep (1 / 4 : ℝ) prev.1 (ω (t, 0))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.2
      let gNext := pageGradUpdate (finiteSumGrad fun _ : Fin 1 ↦ id) (fun _ : Fin 1 ↦ id)
        prev.2 prev.1 wNext (ω (t, 1)) 0
      (wNext, gNext)

private lemma pageErrWG_measurable (t : ℕ) :
    Measurable[pageErrℱ t] (fun ω ↦ (pageErrWG t ω).1) ∧
    Measurable[pageErrℱ t] (fun ω ↦ (pageErrWG t ω).2) := by
  suffices h : ∃ φ : ({k : ℕ × Fin 2 | k.1 < t} → Bool) →
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ,
      Measurable φ ∧
      pageErrWG t = fun ω ↦ φ (({k : ℕ × Fin 2 | k.1 < t} : Set _).domRestrict ω) by
    rcases h with ⟨φ, hφ, heq⟩
    have hm : Measurable[pageErrℱ t] (pageErrWG t) := by
      rw [heq]
      exact hφ.comp (@comap_measurable PageErrΩ ({k : ℕ × Fin 2 | k.1 < t} → Bool)
        MeasurableSpace.pi ({k : ℕ × Fin 2 | k.1 < t} : Set _).domRestrict)
    exact ⟨measurable_fst.comp hm, measurable_snd.comp hm⟩
  induction t with
  | zero => exact ⟨fun _ ↦ (0, errE0), measurable_const, by funext ω; rfl⟩
  | succ t ih =>
    rcases ih with ⟨φt, hφt, heqt⟩
    let prev : ({k : ℕ × Fin 2 | k.1 < t + 1} → Bool) → ({k : ℕ × Fin 2 | k.1 < t} → Bool) :=
      fun y k ↦ y ⟨k.1, Nat.lt_succ_of_lt k.2⟩
    have hprev_m : Measurable prev := measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : {k : ℕ × Fin 2 | k.1 < t + 1})
    let c₀ : ({k : ℕ × Fin 2 | k.1 < t + 1} → Bool) → Bool :=
      fun y ↦ y ⟨(t, 0), Nat.lt_succ_self t⟩
    let s₀ : ({k : ℕ × Fin 2 | k.1 < t + 1} → Bool) → Bool :=
      fun y ↦ y ⟨(t, 1), Nat.lt_succ_self t⟩
    let wNextFn : ({k : ℕ × Fin 2 | k.1 < t + 1} → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ bernoulliLoraStep (1 / 4 : ℝ) (φt (prev y)).1 (c₀ y)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) (φt (prev y)).2
    have hW_prev : Measurable (fun y ↦ (φt (prev y)).1) := measurable_fst.comp (hφt.comp hprev_m)
    have hG_prev : Measurable (fun y ↦ (φt (prev y)).2) := measurable_snd.comp (hφt.comp hprev_m)
    have hwNext_m : Measurable wNextFn := (measurable_bernoulliLoraStep (1 / 4 : ℝ)).comp
      (hW_prev.prodMk (((measurable_pi_apply _).prodMk
        (measurable_const.prodMk measurable_const)).prodMk hG_prev))
    let φsucc : ({k : ℕ × Fin 2 | k.1 < t + 1} → Bool) →
        Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦
        let wN := wNextFn y
        let gN := if s₀ y then wN else (φt (prev y)).2 + (wN - (φt (prev y)).1)
        (wN, gN)
    have hgNext_m : Measurable (fun y ↦
        if s₀ y then wNextFn y else (φt (prev y)).2 + (wNextFn y - (φt (prev y)).1)) := by
      refine Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
        hwNext_m ?_
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      exact ((Matrix.measurable_apply (i := i) (j := j)).comp hG_prev).add
        (((Matrix.measurable_apply (i := i) (j := j)).comp hwNext_m).sub
          ((Matrix.measurable_apply (i := i) (j := j)).comp hW_prev))
    refine ⟨φsucc, hwNext_m.prodMk hgNext_m, ?_⟩
    funext ω
    have ht : pageErrWG t ω = φt (({k : ℕ × Fin 2 | k.1 < t} : Set _).domRestrict ω) :=
      congrFun heqt ω
    simp only [pageErrWG, ht, pageGradUpdate_def, finiteSumGrad_def, Fin.sum_univ_one,
      Nat.cast_one, inv_one, one_smul, id_eq]
    rfl

private lemma pageErrℱ_le_𝒢 (t : ℕ) : pageErrℱ t ≤ pageErr𝒢 t := by
  let incl : ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} → Bool) →
      ({k : ℕ × Fin 2 | k.1 < t} → Bool) :=
    fun y k ↦ y ⟨k.1, Or.inl k.2⟩
  have hincl : Measurable incl := measurable_pi_iff.mpr fun k ↦
    measurable_pi_apply (⟨k.1, Or.inl k.2⟩ : {k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)})
  have hcomp : (({k : ℕ × Fin 2 | k.1 < t} : Set (ℕ × Fin 2)).domRestrict :
      PageErrΩ → ({k : ℕ × Fin 2 | k.1 < t} → Bool)) =
      incl ∘ ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} : Set (ℕ × Fin 2)).domRestrict :=
    rfl
  rw [pageErrℱ, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hincl.comap_le

private lemma pageErrW_succ_measurable (t : ℕ) :
    Measurable[pageErr𝒢 t] (fun ω ↦ (pageErrWG (t + 1) ω).1) := by
  have hmℱ_le := pageErrℱ_le_𝒢 t
  have hW_m := (pageErrWG_measurable t).1.mono hmℱ_le le_rfl
  have hG_m := (pageErrWG_measurable t).2.mono hmℱ_le le_rfl
  have hc_m : Measurable[pageErr𝒢 t] (fun ω : PageErrΩ ↦ ω (t, 0)) := by
    let ev : ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} → Bool) → Bool :=
      fun y ↦ y ⟨(t, 0), Or.inr ⟨rfl, rfl⟩⟩
    have hev : Measurable ev := measurable_pi_apply _
    have heq : (fun ω : PageErrΩ ↦ ω (t, 0)) =
        ev ∘ ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} : Set _).domRestrict := rfl
    rw [heq]
    exact hev.comp (@comap_measurable PageErrΩ _ MeasurableSpace.pi
      ({k : ℕ × Fin 2 | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)} : Set _).domRestrict)
  have heq : (fun ω : PageErrΩ ↦ (pageErrWG (t + 1) ω).1) =
      fun ω ↦ bernoulliLoraStep (1 / 4 : ℝ) (pageErrWG t ω).1 (ω (t, 0))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) (pageErrWG t ω).2 := rfl
  rw [heq]
  exact (measurable_bernoulliLoraStep (1 / 4 : ℝ)).comp
    (hW_m.prodMk ((hc_m.prodMk (measurable_const.prodMk measurable_const)).prodMk hG_m))

private lemma finiteSumGrad_one_id (W : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteSumGrad (fun _ : Fin 1 ↦ id) W = W := by
  simp [finiteSumGrad_def]

private lemma finiteSumObj_one_quad (W : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteSumObj (fun _ : Fin 1 ↦ fun V : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖V‖ ^ 2 / 2) W =
      ‖W‖ ^ 2 / 2 := by
  simp [finiteSumObj_def]

/-- Counterexample to the Appendix C.4 display (`arXiv_p-lora.tex` line 1788) of
Theorem `\label{th:B_LoRA_PAGE}`, which prints `+ q * ‖G⁰ - ∇f(W⁰)‖_F^2 / T * (λ_max^p / λ_min^p)`
instead of `+ ‖G⁰ - ∇f(W⁰)‖_F^2 / (q * T) * (λ_max^p / λ_min^p)`. Every standing and local
hypothesis of `page_non_cvx` holds on `2 × 2` matrices (`N = 1` on `Fin 1`, `r = 2`, `B = A = 1`,
`p = 1/2`, `L = 1`, `f* = 0`, `q = 1/10`, `γ = 1/4 ≤ 1/4`, `W⁰ = 0`, `G⁰ = errE0`, `T = 4`), so
the repaired Main Theorem 4 bound holds simultaneously while the Appendix C.4 RHS `1 / 40` is
strictly exceeded (`(0 + 305 / 1280) / 4 = 61 / 1024 > 1 / 40`). -/
theorem erratum_page_non_cvx_app_b5 :
    let fLoc : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ W ↦ ‖W‖ ^ 2 / 2
    let gradLoc : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ id
    let W : ℕ → PageErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun t ω ↦ (pageErrWG t ω).1
    let G : ℕ → PageErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun t ω ↦ (pageErrWG t ω).2
    let Hbar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : Hbar.IsHermitian := Matrix.isHermitian_one
    let γ : ℝ := 1 / 4
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 10
    let T : ℕ := 4
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (fLoc i) (gradLoc i)) ∧
    (∀ V, 0 ≤ finiteSumObj fLoc V) ∧
    0 < lambdaMinP p Hbar hH Hbar hH ∧
    γ ≤ 1 / (1 * (1 + √(((1 - q) / q) * lambdaMaxP p Hbar hH Hbar hH))) ∧
    (∫ x : ℕ × PageErrΩ, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod pageErrMeasure) ≤
      2 * (∫ ω, (finiteSumObj fLoc (W 0 ω) - 0) ∂pageErrMeasure) /
          (γ * lambdaMinP p Hbar hH Hbar hH * T) +
        (∫ ω, ‖G 0 ω - finiteSumGrad gradLoc (W 0 ω)‖ ^ 2 ∂pageErrMeasure) / (q * T) *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) ∧
    (∫ x : ℕ × PageErrΩ, ‖finiteSumGrad gradLoc (W x.1 x.2)‖ ^ 2
        ∂((uniformIndexMeasure T).prod pageErrMeasure) >
      2 * (∫ ω, (finiteSumObj fLoc (W 0 ω) - 0) ∂pageErrMeasure) /
          (γ * lambdaMinP p Hbar hH Hbar hH * T) +
        q * (∫ ω, ‖G 0 ω - finiteSumGrad gradLoc (W 0 ω)‖ ^ 2 ∂pageErrMeasure) / T *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) := by
  dsimp only
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  obtain ⟨hlamMin, hlamMax⟩ := lambdaMinMax_one_two
  have hsmooth : ∀ _ : Fin 1,
      TauCeti.HasLipschitzGrad 1 (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖W‖ ^ 2 / 2) id :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hlow : ∀ V : Matrix (Fin 2) (Fin 2) ℝ,
      0 ≤ finiteSumObj (fun _ : Fin 1 ↦ fun W ↦ ‖W‖ ^ 2 / 2) V := fun V ↦ by
    rw [finiteSumObj_one_quad]; positivity
  have hγ_le : (1 / 4 : ℝ) ≤
      1 / (1 * (1 + √(((1 - (1 / 10 : ℝ)) / (1 / 10 : ℝ)) *
        lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH))) := by
    rw [hlamMax]
    have h9 : (1 - (1 / 10 : ℝ)) / (1 / 10 : ℝ) * 1 = 9 := by norm_num
    have hs9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9, hs9]
    norm_num
  have hm𝒢 : ∀ t, pageErr𝒢 t ≤ MeasurableSpace.pi := fun t ↦ (Set.measurable_restrict _).comap_le
  have hpc : ∀ t, pageErrMeasure.map (fun ω : PageErrΩ ↦ ω (t, 0)) =
      bernoulliBoolMeasure (1 / 2 : ℝ) (by norm_num) (by norm_num) := fun t ↦ by
    rw [pageErrMeasure, Measure.infinitePi_map_eval]
    simpa [pageErrCoinLaw] using fairCoinMeasure_eq_bernoulliHalf
  have hps : ∀ t, pageErrMeasure.map (fun ω : PageErrΩ ↦ ω (t, 1)) =
      bernoulliBoolMeasure (1 / 10 : ℝ) (by norm_num) (by norm_num) := fun t ↦ by
    rw [pageErrMeasure, Measure.infinitePi_map_eval]
    simp [pageErrCoinLaw]
  have hidx_unif : ∀ _t : ℕ,
      pageErrMeasure.map (fun _ : PageErrΩ ↦ (0 : Fin 1)) = uniformFinMeasure 1 := fun _ ↦ by
    ext s hs
    by_cases h0 : (0 : Fin 1) ∈ s
    · have hpre : (fun _ : PageErrΩ ↦ (0 : Fin 1)) ⁻¹' s = Set.univ := by ext; simp [h0]
      have hs1 : s = Set.univ := Set.eq_univ_of_forall fun i ↦ by
        rw [Fin.eq_zero i]; exact h0
      rw [Measure.map_apply measurable_const hs, hpre, hs1, measure_univ, measure_univ]
    · have hpre : (fun _ : PageErrΩ ↦ (0 : Fin 1)) ⁻¹' s = ∅ := by ext; simp [h0]
      have hs0 : s = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
        rw [Fin.eq_zero i] at hi; exact h0 hi
      rw [Measure.map_apply measurable_const hs, hpre, hs0, measure_empty, measure_empty]
  have hind_sketch : ∀ t, Indep (MeasurableSpace.comap
      (fun ω : PageErrΩ ↦ (ω (t, 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) inferInstance)
      (pageErrℱ t) pageErrMeasure := fun t ↦ by
    let U : Set (ℕ × Fin 2) := {(t, 0)}
    let S : Set (ℕ × Fin 2) := {k | k.1 < t}
    have hUS : Disjoint U S := by
      rw [Set.disjoint_left]
      intro k hkU hkS
      rw [Set.mem_singleton_iff] at hkU
      subst hkU
      exact Nat.lt_irrefl t hkS
    have hindUS := TauCeti.Probability.indepFun_domRestrict_infinitePi pageErrCoinLaw hUS
    change Indep (MeasurableSpace.pi.comap U.domRestrict) (pageErrℱ t) pageErrMeasure at hindUS
    let ψ : (U → Bool) → Bool × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ (y ⟨(t, 0), rfl⟩, 1, 1)
    have hψ : Measurable ψ :=
      (measurable_pi_apply _).prodMk (measurable_const.prodMk measurable_const)
    have hle : MeasurableSpace.comap
        (fun ω : PageErrΩ ↦ (ω (t, 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) inferInstance ≤
        MeasurableSpace.pi.comap U.domRestrict := by
      have heq : (fun ω : PageErrΩ ↦ (ω (t, 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) = ψ ∘ U.domRestrict := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_left hindUS hle
  have hind_page : ∀ t, Indep (MeasurableSpace.comap
      (fun ω : PageErrΩ ↦ (ω (t, 1), (0 : Fin 1))) inferInstance)
      (pageErr𝒢 t) pageErrMeasure := fun t ↦ by
    let U : Set (ℕ × Fin 2) := {(t, 1)}
    let S : Set (ℕ × Fin 2) := {k | k.1 < t ∨ (k.1 = t ∧ k.2 = 0)}
    have hUS : Disjoint U S := by
      rw [Set.disjoint_left]
      intro k hkU hkS
      rw [Set.mem_singleton_iff] at hkU
      subst hkU
      rcases hkS with hlt | ⟨_, h2⟩
      · exact Nat.lt_irrefl t hlt
      · exact one_ne_zero h2
    have hindUS := TauCeti.Probability.indepFun_domRestrict_infinitePi pageErrCoinLaw hUS
    change Indep (MeasurableSpace.pi.comap U.domRestrict) (pageErr𝒢 t) pageErrMeasure at hindUS
    let ψ : (U → Bool) → Bool × Fin 1 := fun y ↦ (y ⟨(t, 1), rfl⟩, 0)
    have hψ : Measurable ψ := (measurable_pi_apply _).prodMk measurable_const
    have hle : MeasurableSpace.comap
        (fun ω : PageErrΩ ↦ (ω (t, 1), (0 : Fin 1))) inferInstance ≤
        MeasurableSpace.pi.comap U.domRestrict := by
      have heq : (fun ω : PageErrΩ ↦ (ω (t, 1), (0 : Fin 1))) = ψ ∘ U.domRestrict := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_left hindUS hle
  have hlam : 0 < lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH := by rw [hlamMin]; norm_num
  have hrepaired := page_non_cvx pageErrℱ_le_𝒢 hm𝒢 hsmooth hlow one_pos (by norm_num)
    (fun s ↦ (pageErrWG_measurable s).1) (fun s ↦ (pageErrWG_measurable s).2)
    pageErrW_succ_measurable (fun _ _ ↦ memLp_const _) (fun _ _ ↦ memLp_const _)
    (fun s ↦ measurable_pi_apply (s, 0)) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (by norm_num) (by norm_num) hpc
    (fun s ↦ indepFun_const_right _ _) (fun s ↦ indepFun_const_right _ _) hind_sketch
    hH hH (fun _ ↦ matIntegral_leftProj_const_one _) (fun _ ↦ matIntegral_rightProj_const_one _)
    (fun s ↦ measurable_pi_apply (s, 1)) (fun _ ↦ measurable_const)
    (by norm_num) (by norm_num) hps hidx_unif (fun _ ↦ indepFun_const_right _ _) hind_page
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (T := 4) (by decide) hlam hγ_le
  refine ⟨hsmooth, hlow, hlam, hγ_le, hrepaired, ?_⟩
  have hW1 : ∀ ω : PageErrΩ, (pageErrWG 1 ω).1 = -(1 / 4 : ℝ) • errE0 := fun ω ↦ by
    change bernoulliLoraStep (1 / 4 : ℝ) 0 (ω (0, 0)) 1 1 errE0 = _
    rw [bernoulliLoraStep_one_two, zero_sub, neg_smul]
  have hW1_norm : ∫ ω : PageErrΩ, ‖(pageErrWG 1 ω).1‖ ^ 2 ∂pageErrMeasure = 1 / 16 := by
    have heq : (fun ω : PageErrΩ ↦ ‖(pageErrWG 1 ω).1‖ ^ 2) = fun _ ↦ 1 / 16 := by
      funext ω
      rw [hW1 ω, norm_sq_smul_errE0]
      norm_num
    rw [heq, integral_const, probReal_univ, one_smul]
  have hG1 : ∀ ω : PageErrΩ, (pageErrWG 1 ω).2 =
      if ω (0, 1) then -(1 / 4 : ℝ) • errE0 else (3 / 4 : ℝ) • errE0 := fun ω ↦ by
    change pageGradUpdate (finiteSumGrad fun _ : Fin 1 ↦ id) (fun _ : Fin 1 ↦ id)
      errE0 0 ((pageErrWG 1 ω).1) (ω (0, 1)) 0 = _
    rw [hW1 ω]
    cases ω (0, 1)
    · rw [pageGradUpdate_false]
      ext i j; simp; ring
    · rw [pageGradUpdate_true, finiteSumGrad_one_id]
      simp
  have hW2 : ∀ ω : PageErrΩ, (pageErrWG 2 ω).1 =
      if ω (0, 1) then -(3 / 16 : ℝ) • errE0 else -(7 / 16 : ℝ) • errE0 := fun ω ↦ by
    change bernoulliLoraStep (1 / 4 : ℝ) ((pageErrWG 1 ω).1) (ω (1, 0)) 1 1
      ((pageErrWG 1 ω).2) = _
    rw [bernoulliLoraStep_one_two, hW1 ω, hG1 ω]
    cases ω (0, 1) <;> { ext i j; simp; ring }
  have hW2_norm : ∫ ω : PageErrΩ, ‖(pageErrWG 2 ω).1‖ ^ 2 ∂pageErrMeasure = 225 / 1280 := by
    let ψ : Bool → ℝ := fun b ↦ if b then (3 / 16 : ℝ) ^ 2 else (7 / 16 : ℝ) ^ 2
    have heq : (fun ω : PageErrΩ ↦ ‖(pageErrWG 2 ω).1‖ ^ 2) = fun ω ↦ ψ (ω (0, 1)) := by
      funext ω
      rw [hW2 ω]
      cases ω (0, 1) <;> simp [ψ, norm_sq_smul_errE0]
    have hm_pi : Measurable (fun ω : PageErrΩ ↦ ω (0, 1)) := measurable_pi_apply (0, 1)
    have him : ∫ ω : PageErrΩ, ψ (ω (0, 1)) ∂pageErrMeasure =
        ∫ b : Bool, ψ b ∂(pageErrMeasure.map (fun ω ↦ ω (0, 1))) :=
      (integral_map hm_pi.aemeasurable
        (measurable_of_countable ψ).stronglyMeasurable.aestronglyMeasurable).symm
    rw [heq, him, hps 0, integral_bernoulliBoolMeasure]
    simp only [ψ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  have hgrad_m : ∀ t : ℕ, Measurable (fun ω : PageErrΩ ↦
      ‖finiteSumGrad (fun _ : Fin 1 ↦ id) (pageErrWG t ω).1‖ ^ 2) := fun t ↦ by
    simp_rw [finiteSumGrad_one_id]
    have hWm := (pageErrWG_measurable t).1.mono
      ((Set.measurable_restrict _).comap_le) le_rfl
    have heq : (fun ω : PageErrΩ ↦ ‖(pageErrWG t ω).1‖ ^ 2) =
        fun ω ↦ ‖matToEucl 2 2 (pageErrWG t ω).1‖ ^ 2 := by funext ω; rw [norm_matToEucl]
    rw [heq]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl 2 2).comp hWm)
  have hW_lp : ∀ t : ℕ, MatMemLpTwo (fun ω : PageErrΩ ↦ (pageErrWG t ω).1) pageErrMeasure :=
    fun t ↦ (matMemLpTwo_page_iter (P := pageErrMeasure)
      (fLoc := fun _ W ↦ ‖W‖ ^ 2 / 2) (gradLoc := fun _ ↦ id)
      (W := fun s ω ↦ (pageErrWG s ω).1) (G := fun s ω ↦ (pageErrWG s ω).2)
      (s := fun s ω ↦ ω (s, 1)) (idx := fun _ _ ↦ (0 : Fin 1))
      pageErrℱ_le_𝒢 hm𝒢 hsmooth
      (fun s ↦ (pageErrWG_measurable s).2) (fun _ _ ↦ memLp_const _) (fun _ _ ↦ memLp_const _)
      (fun s ↦ measurable_pi_apply (s, 0)) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) t).1
  have hgrad_int : ∀ t : ℕ, Integrable (fun ω : PageErrΩ ↦
      ‖finiteSumGrad (fun _ : Fin 1 ↦ id) (pageErrWG t ω).1‖ ^ 2) pageErrMeasure := fun t ↦ by
    simp_rw [finiteSumGrad_one_id]
    exact (hW_lp t).integrable_norm_sq
  rw [integral_prod_uniformIndexMeasure 4 hgrad_m hgrad_int]
  simp_rw [finiteSumGrad_one_id, finiteSumObj_one_quad]
  have hW0_zero : (fun ω : PageErrΩ ↦ ‖(pageErrWG 0 ω).1‖ ^ 2 / 2 - 0) = fun _ ↦ 0 := by
    funext ω; simp [pageErrWG]
  have hG0_one : (fun ω : PageErrΩ ↦ ‖(pageErrWG 0 ω).2 - (pageErrWG 0 ω).1‖ ^ 2) =
      fun _ ↦ 1 := by
    funext ω
    change ‖errE0 - 0‖ ^ 2 = 1
    rw [sub_zero, ← one_smul ℝ errE0, norm_sq_smul_errE0]
    norm_num
  have hW3_nn : 0 ≤ ∫ ω : PageErrΩ, ‖(pageErrWG 3 ω).1‖ ^ 2 ∂pageErrMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsum4 : ∑ t ∈ Finset.range 4, ∫ ω : PageErrΩ, ‖(pageErrWG t ω).1‖ ^ 2 ∂pageErrMeasure =
      (∫ ω, ‖(pageErrWG 0 ω).1‖ ^ 2 ∂pageErrMeasure) +
      (∫ ω, ‖(pageErrWG 1 ω).1‖ ^ 2 ∂pageErrMeasure) +
      (∫ ω, ‖(pageErrWG 2 ω).1‖ ^ 2 ∂pageErrMeasure) +
      (∫ ω, ‖(pageErrWG 3 ω).1‖ ^ 2 ∂pageErrMeasure) := by
    simp [Finset.sum_range_succ, add_assoc]
  have hW0_norm : ∫ ω : PageErrΩ, ‖(pageErrWG 0 ω).1‖ ^ 2 ∂pageErrMeasure = 0 := by
    simp [pageErrWG]
  rw [hsum4, hW0_norm, hW1_norm, hW2_norm, hW0_zero, hG0_one, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, hlamMin, hlamMax]
  linarith

end Erratum1PAGE

/-! ### Errata 2 & 3: `QGD` Non-Convex Missing `L` Factor and `QGD-PL` Missing `Δ*` Factor -/

section Errata2And3QGD

open scoped Matrix.Norms.Frobenius

/-- Sample space for the `QGD` counterexamples: independent fair coins per `(t, Sum.inl 0)` and
`(t, Sum.inr l)`. -/
abbrev QgdErrΩ : Type := (ℕ × (Fin 1 ⊕ Fin 2)) → Bool

/-- Product fair-coin measure on `QgdErrΩ`. -/
def qgdErrMeasure : Measure QgdErrΩ :=
  Measure.infinitePi fun _ ↦ Optimization.fairCoinMeasure

/-- Product probability measure instance for `qgdErrMeasure`. -/
instance instIsProbabilityMeasure_qgdErr : IsProbabilityMeasure qgdErrMeasure := by
  rw [qgdErrMeasure]
  infer_instance

/-- Filtration generated by coordinates strictly before step `t` on `QgdErrΩ`. -/
@[instance_reducible]
def qgdErrℱ (t : ℕ) : MeasurableSpace QgdErrΩ :=
  MeasurableSpace.pi.comap
    ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} : Set (ℕ × (Fin 1 ⊕ Fin 2))).domRestrict

/-- Local worker objective `f_l W = (L / 2) ‖W ∓ α E_{00}‖_F^2` for `l ∈ Fin 2`. -/
def qgdLocObj (L α : ℝ) (l : Fin 2) (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if l = 0 then (L / 2) * ‖W - α • errE0‖ ^ 2 else (L / 2) * ‖W + α • errE0‖ ^ 2

/-- Local worker gradient `∇f_l W = L (W ∓ α E_{00})` for `l ∈ Fin 2`. -/
def qgdLocGrad (L α : ℝ) (l : Fin 2) (W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then L • (W - α • errE0) else L • (W + α • errE0)

private lemma hasLipschitzGrad_qgdLoc (L α : ℝ) (hL : 0 ≤ L) (l : Fin 2) :
    TauCeti.HasLipschitzGrad L (qgdLocObj L α l) (qgdLocGrad L α l) := by
  fin_cases l
  · change TauCeti.HasLipschitzGrad L
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (L / 2) * ‖W - α • errE0‖ ^ 2)
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ L • (W - α • errE0))
    exact hasLipschitzGrad_shifted_quad hL (α • errE0)
  · have h := hasLipschitzGrad_shifted_quad hL (-(α • errE0))
    have hf : (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (L / 2) * ‖W - -(α • errE0)‖ ^ 2) =
        qgdLocObj L α 1 := by
      funext W; simp [qgdLocObj, sub_neg_eq_add]
    have hg : (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ L • (W - -(α • errE0))) =
        qgdLocGrad L α 1 := by
      funext W; simp [qgdLocGrad, sub_neg_eq_add]
    change TauCeti.HasLipschitzGrad L (qgdLocObj L α 1) (qgdLocGrad L α 1)
    rw [← hf, ← hg]
    exact h

private lemma finiteSumObj_qgdLoc (L α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteSumObj (qgdLocObj L α) W = (L / 2) * ‖W‖ ^ 2 + (L / 2) * α ^ 2 := by
  rw [finiteSumObj_def, Fin.sum_univ_two]
  change (2 : ℝ)⁻¹ * (qgdLocObj L α 0 W + qgdLocObj L α 1 W) = _
  simp only [qgdLocObj, ↓reduceIte, one_ne_zero]
  have h1 := norm_sub_sq_real W (α • errE0)
  have h2 := norm_add_sq_real W (α • errE0)
  have h3 := norm_sq_smul_errE0 α
  rw [h1, h2, h3]
  ring

private lemma finiteSumGrad_qgdLoc (L α : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteSumGrad (qgdLocGrad L α) W = L • W := by
  ext i j
  rw [finiteSumGrad_def, Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_two]
  change (2 : ℝ)⁻¹ * (qgdLocGrad L α 0 W i j + qgdLocGrad L α 1 W i j) = (L • W) i j
  simp [qgdLocGrad, smul_eq_mul]
  ring

private lemma functionDissimilarity_qgdLoc {L : ℝ} (hL : 0 ≤ L) (α : ℝ) :
    FunctionDissimilarity (qgdLocObj L α) ((L / 2) * α ^ 2) (fun _ ↦ 0) := by
  refine ⟨fun W ↦ ?_, fun l W ↦ ?_, ?_⟩
  · change (L / 2) * α ^ 2 ≤ finiteSumObj (qgdLocObj L α) W
    rw [finiteSumObj_qgdLoc]
    have : 0 ≤ (L / 2) * ‖W‖ ^ 2 := by positivity
    linarith
  · fin_cases l <;> { dsimp [qgdLocObj]; positivity }
  · simp only [Nat.cast_ofNat, Finset.sum_const_zero, mul_zero]
    positivity

/-- Iterate trajectory for the `QGD` counterexamples (`Errata 2` and `3`). -/
def qgdErrIter (L α γ : ℝ) : ℕ → QgdErrΩ → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 0
  | t + 1, ω =>
      bernoulliLoraStep γ (qgdErrIter L α γ t ω) (ω (t, Sum.inl 0))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α)
          (fun l ↦ ω (t, Sum.inr l)) (qgdErrIter L α γ t ω))

private lemma measurable_qgdGradEstimator_local (L α : ℝ) :
    Measurable (Function.uncurry
      (qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α))) := by
  have hg : ∀ l : Fin 2, Measurable (qgdLocGrad L α l) := fun l ↦ by
    fin_cases l
    · change Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ L • (W - α • errE0))
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).sub measurable_const)
    · change Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ L • (W + α • errE0))
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).add measurable_const)
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable (fun p : (Fin 2 → Bool) × Matrix (Fin 2) (Fin 2) ℝ ↦
    ((2 : ℝ)⁻¹ • ∑ l : Fin 2, fairSparsifier (p.1 l) (qgdLocGrad L α l p.2)) i j)
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hpair : Measurable (fun p : (Fin 2 → Bool) × Matrix (Fin 2) (Fin 2) ℝ ↦
      (p.1 l, qgdLocGrad L α l p.2)) :=
    ((measurable_pi_apply l).comp measurable_fst).prodMk ((hg l).comp measurable_snd)
  exact (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_fairSparsifier.comp hpair)

private lemma qgdErrIter_measurable (L α γ : ℝ) (t : ℕ) :
    Measurable[qgdErrℱ t] (qgdErrIter L α γ t) := by
  suffices h : ∃ φ : ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} → Bool) → Matrix (Fin 2) (Fin 2) ℝ,
      Measurable φ ∧ qgdErrIter L α γ t =
        fun ω ↦ φ (({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} : Set _).domRestrict ω) by
    rcases h with ⟨φ, hφ, heq⟩
    rw [heq]
    exact hφ.comp (@comap_measurable QgdErrΩ _ MeasurableSpace.pi
      ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} : Set _).domRestrict)
  induction t with
  | zero => exact ⟨fun _ ↦ 0, measurable_const, by funext ω; rfl⟩
  | succ t ih =>
    rcases ih with ⟨φt, hφt, heqt⟩
    let prev : ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t + 1} → Bool) →
        ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} → Bool) :=
      fun y k ↦ y ⟨k.1, Nat.lt_succ_of_lt k.2⟩
    have hprev_m : Measurable prev := measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : {k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t + 1})
    have hW_prev : Measurable (fun y ↦ φt (prev y)) := hφt.comp hprev_m
    let c₀ : ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t + 1} → Bool) → Bool :=
      fun y ↦ y ⟨(t, Sum.inl 0), Nat.lt_succ_self t⟩
    let ξ₀ : ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t + 1} → Bool) → Fin 2 → Bool :=
      fun y l ↦ y ⟨(t, Sum.inr l), Nat.lt_succ_self t⟩
    have hc_m : Measurable c₀ := measurable_pi_apply _
    have hξ_m : Measurable ξ₀ := measurable_pi_iff.mpr fun l ↦ measurable_pi_apply _
    have hg_m : Measurable (fun y ↦
        qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α) (ξ₀ y) (φt (prev y))) :=
      (measurable_qgdGradEstimator_local L α).comp (hξ_m.prodMk hW_prev)
    let φsucc : ({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t + 1} → Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ bernoulliLoraStep γ (φt (prev y)) (c₀ y) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α) (ξ₀ y) (φt (prev y)))
    have hφsucc_m : Measurable φsucc := (measurable_bernoulliLoraStep γ).comp
      (hW_prev.prodMk ((hc_m.prodMk (measurable_const.prodMk measurable_const)).prodMk hg_m))
    refine ⟨φsucc, hφsucc_m, ?_⟩
    funext ω
    have ht : qgdErrIter L α γ t ω =
        φt (({k : ℕ × (Fin 1 ⊕ Fin 2) | k.1 < t} : Set _).domRestrict ω) := congrFun heqt ω
    change bernoulliLoraStep γ (qgdErrIter L α γ t ω) (ω (t, Sum.inl 0)) 1 1
      (qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α)
        (fun l ↦ ω (t, Sum.inr l)) (qgdErrIter L α γ t ω)) = _
    rw [ht]
    rfl

private lemma qgdErr_prob_setup (t : ℕ) :
    qgdErrMeasure.map (fun ω : QgdErrΩ ↦ ω (t, Sum.inl 0)) =
      bernoulliBoolMeasure (1 / 2 : ℝ) (by norm_num) (by norm_num) ∧
    qgdErrMeasure.map (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) =
      Measure.pi (fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) ∧
    IndepFun (fun ω : QgdErrΩ ↦
        (ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) qgdErrMeasure ∧
    Indep (MeasurableSpace.comap
        (fun ω : QgdErrΩ ↦ ((ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ)), fun l : Fin 2 ↦ ω (t, Sum.inr l))) inferInstance)
      (qgdErrℱ t) qgdErrMeasure := by
  have hpc : qgdErrMeasure.map (fun ω : QgdErrΩ ↦ ω (t, Sum.inl 0)) =
      bernoulliBoolMeasure (1 / 2 : ℝ) (by norm_num) (by norm_num) := by
    rw [qgdErrMeasure, Measure.infinitePi_map_eval, fairCoinMeasure_eq_bernoulliHalf]
  have hEvalIndep : iIndepFun (fun k (ω : QgdErrΩ) ↦ ω k) qgdErrMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hξ_pi : qgdErrMeasure.map (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) =
      Measure.pi (fun _ : Fin 2 ↦ Optimization.fairCoinMeasure) := by
    let emb : Fin 2 ↪ ℕ × (Fin 1 ⊕ Fin 2) :=
      ⟨fun l ↦ (t, Sum.inr l), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩
    have hind_l : iIndepFun (fun (l : Fin 2) (ω : QgdErrΩ) ↦ ω (t, Sum.inr l)) qgdErrMeasure :=
      hEvalIndep.precomp emb.injective
    have hm_l : ∀ l : Fin 2, Measurable (fun ω : QgdErrΩ ↦ ω (t, Sum.inr l)) :=
      fun l ↦ measurable_pi_apply (t, Sum.inr l)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun l ↦ (hm_l l).aemeasurable)] at hind_l
    rw [hind_l]
    congr 1
    funext l
    rw [qgdErrMeasure, Measure.infinitePi_map_eval]
  have hind_sketch_ξ : IndepFun (fun ω : QgdErrΩ ↦
        (ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) qgdErrMeasure := by
    let U : Set (ℕ × (Fin 1 ⊕ Fin 2)) := {(t, Sum.inl 0)}
    let V : Set (ℕ × (Fin 1 ⊕ Fin 2)) := {(t, Sum.inr 0), (t, Sum.inr 1)}
    have hUV : Disjoint U V := by
      rw [Set.disjoint_left]
      intro k hkU hkV
      rw [Set.mem_singleton_iff] at hkU
      subst hkU
      simp [V] at hkV
    have hindUV := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ × (Fin 1 ⊕ Fin 2) ↦ Optimization.fairCoinMeasure) hUV
    change IndepFun U.domRestrict V.domRestrict qgdErrMeasure at hindUV
    let ψU : (U → Bool) → Bool × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ (y ⟨(t, Sum.inl 0), rfl⟩, 1, 1)
    let ψV : (V → Bool) → (Fin 2 → Bool) := fun y l ↦
      y ⟨(t, Sum.inr l), by fin_cases l <;> simp [V]⟩
    have hψU : Measurable ψU :=
      (measurable_pi_apply _).prodMk (measurable_const.prodMk measurable_const)
    have hψV : Measurable ψV := measurable_pi_iff.mpr fun l ↦ measurable_pi_apply _
    exact hindUV.comp hψU hψV
  have hind_joint : Indep (MeasurableSpace.comap
        (fun ω : QgdErrΩ ↦ ((ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ)), fun l : Fin 2 ↦ ω (t, Sum.inr l))) inferInstance)
      (qgdErrℱ t) qgdErrMeasure := by
    let Tset : Set (ℕ × (Fin 1 ⊕ Fin 2)) := {k | k.1 = t}
    let S : Set (ℕ × (Fin 1 ⊕ Fin 2)) := {k | k.1 < t}
    have hTS : Disjoint Tset S := by
      rw [Set.disjoint_left]
      intro k hkT hkS
      exact Nat.ne_of_lt hkS hkT
    have hindTS := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ × (Fin 1 ⊕ Fin 2) ↦ Optimization.fairCoinMeasure) hTS
    change Indep (MeasurableSpace.pi.comap Tset.domRestrict) (qgdErrℱ t) qgdErrMeasure at hindTS
    let ψ : (Tset → Bool) →
        (Bool × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) × (Fin 2 → Bool) :=
      fun y ↦ ((y ⟨(t, Sum.inl 0), rfl⟩, 1, 1), fun l ↦ y ⟨(t, Sum.inr l), rfl⟩)
    have hψ : Measurable ψ :=
      ((measurable_pi_apply _).prodMk (measurable_const.prodMk measurable_const)).prodMk
        (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply _)
    have hle : MeasurableSpace.comap
        (fun ω : QgdErrΩ ↦ ((ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ)), fun l : Fin 2 ↦ ω (t, Sum.inr l))) inferInstance ≤
        MeasurableSpace.pi.comap Tset.domRestrict := by
      have heq : (fun ω : QgdErrΩ ↦ ((ω (t, Sum.inl 0), (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ)), fun l : Fin 2 ↦ ω (t, Sum.inr l))) =
          ψ ∘ Tset.domRestrict := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_left hindTS hle
  exact ⟨hpc, hξ_pi, hind_sketch_ξ, hind_joint⟩

private lemma qgdErrIter_one_eq (L α γ : ℝ) (ω : QgdErrΩ) :
    qgdErrIter L α γ 1 ω =
      (if ω (0, Sum.inr 0) = ω (0, Sum.inr 1) then (0 : ℝ)
        else if ω (0, Sum.inr 0) then γ * L * α else -(γ * L * α)) • errE0 := by
  change bernoulliLoraStep γ 0 (ω (0, Sum.inl 0)) 1 1
    (qgdGradEstimator (fun _ ↦ fairSparsifier) (qgdLocGrad L α)
      (fun l ↦ ω (0, Sum.inr l)) 0) = _
  rw [bernoulliLoraStep_one_two, qgdGradEstimator_def, Fin.sum_univ_two]
  cases h0 : ω (0, Sum.inr 0) <;> cases h1 : ω (0, Sum.inr 1)
  · ext i j; simp [fairSparsifier]
  · ext i j; simp [fairSparsifier, qgdLocGrad, smul_eq_mul]; ring
  · ext i j; simp [fairSparsifier, qgdLocGrad, smul_eq_mul]; ring
  · ext i j; simp [fairSparsifier, qgdLocGrad, smul_eq_mul]

private lemma qgdErrIter_one_norm_sq_int (L α γ : ℝ) :
    ∫ ω : QgdErrΩ, ‖qgdErrIter L α γ 1 ω‖ ^ 2 ∂qgdErrMeasure =
      (1 / 2) * (γ * L * α) ^ 2 := by
  let ψ : (Fin 2 → Bool) → ℝ := fun b ↦
    if b 0 = b 1 then 0 else (γ * L * α) ^ 2
  have heq : (fun ω : QgdErrΩ ↦ ‖qgdErrIter L α γ 1 ω‖ ^ 2) =
      fun ω ↦ ψ (fun l ↦ ω (0, Sum.inr l)) := by
    funext ω
    rw [qgdErrIter_one_eq, norm_sq_smul_errE0]
    cases h0 : ω (0, Sum.inr 0) <;> cases h1 : ω (0, Sum.inr 1) <;>
      simp [ψ, h0, h1]
  have hEvalIndep : iIndepFun (fun k (ω : QgdErrΩ) ↦ ω k) qgdErrMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hind01 : IndepFun (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 0))
      (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 1)) qgdErrMeasure :=
    hEvalIndep.indepFun (by decide)
  have hm0 : Measurable (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 0)) := measurable_pi_apply _
  have hm1 : Measurable (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 1)) := measurable_pi_apply _
  have hmap0 : qgdErrMeasure.map (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 0)) =
      Optimization.fairCoinMeasure := by
    rw [qgdErrMeasure, Measure.infinitePi_map_eval]
  have hmap1 : qgdErrMeasure.map (fun ω : QgdErrΩ ↦ ω (0, Sum.inr 1)) =
      Optimization.fairCoinMeasure := by
    rw [qgdErrMeasure, Measure.infinitePi_map_eval]
  let φ2 : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 0 else (γ * L * α) ^ 2
  have hprod_map : qgdErrMeasure.map (fun ω : QgdErrΩ ↦ (ω (0, Sum.inr 0), ω (0, Sum.inr 1))) =
      Optimization.fairCoinMeasure.prod Optimization.fairCoinMeasure := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable).mp hind01
    rwa [hmap0, hmap1] at hp
  have him : ∫ ω : QgdErrΩ, φ2 (ω (0, Sum.inr 0), ω (0, Sum.inr 1)) ∂qgdErrMeasure =
      ∫ p : Bool × Bool, φ2 p
        ∂(Optimization.fairCoinMeasure.prod Optimization.fairCoinMeasure) := by
    rw [← hprod_map]
    exact (integral_map (hm0.prodMk hm1).aemeasurable
      (measurable_of_countable φ2).stronglyMeasurable.aestronglyMeasurable).symm
  have heq2 : (fun ω : QgdErrΩ ↦ ψ (fun l ↦ ω (0, Sum.inr l))) =
      fun ω ↦ φ2 (ω (0, Sum.inr 0), ω (0, Sum.inr 1)) := rfl
  rw [heq, heq2, him, integral_prod φ2 Integrable.of_finite,
    Optimization.integral_fairCoinMeasure, Optimization.integral_fairCoinMeasure,
    Optimization.integral_fairCoinMeasure]
  simp only [φ2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, smul_eq_mul]
  ring

/-- Counterexample to the printed variance floor of Theorem `\label{th:B_LoRA_QGD}` (Main line 437,
Appendix D.1 line 1955, and Table 1 line 154), which prints
`+ (2 γ L ω Δ* / M) * (λ_max^p / λ_min^p)` instead of `+ (2 γ L^2 ω Δ* / M) * (λ_max^p / λ_min^p)`.
Instantiated on `2 × 2` matrices with `M = 2`, `r = 2`, `B = A = 1` (`λ_min^p = λ_max^p = 1`),
`L = 10`, `α = 1` (`fStar = 5`, `fStarLoc = 0`, `Δ* = 5`), `ω = 1` (`fairSparsifier`),
`γ = 1 / 20`, `W⁰ = 0`, `w_{-1} = 1`, and `T = 2`: every hypothesis of `qgd_non_cvx` holds (so the
repaired `L^2` bound holds simultaneously), yet the LHS equals `100 / 17 > 5 / 2`. -/
theorem erratum_qgd_non_cvx_missing_L :
    let L : ℝ := 10
    let α0 : ℝ := 1
    let fStar : ℝ := 5
    let fStarLoc : Fin 2 → ℝ := fun _ ↦ 0
    let ΔStar : ℝ := fStar - (2 : ℝ)⁻¹ * ∑ l : Fin 2, fStarLoc l
    let ωv : ℝ := 1
    let γ : ℝ := 1 / 20
    let p : ℝ := 1 / 2
    let Hbar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : Hbar.IsHermitian := Matrix.isHermitian_one
    let W := qgdErrIter L α0 γ
    let T : ℕ := 2
    let αw := γ ^ 2 * L ^ 2 * (ωv / 2) * lambdaMaxP p Hbar hH Hbar hH
    (∀ l : Fin 2, TauCeti.HasLipschitzGrad L (qgdLocObj L α0 l) (qgdLocGrad L α0 l)) ∧
    FunctionDissimilarity (qgdLocObj L α0) fStar fStarLoc ∧
    Optimization.IsUnbiasedCompressor (matToEuclOp fairSparsifier)
      Optimization.fairCoinMeasure ωv ∧
    0 < lambdaMinP p Hbar hH Hbar hH ∧
    γ ≤ min (1 / (L * √((ωv / 2) * lambdaMaxP p Hbar hH Hbar hH * T)))
      ((1 / L) * (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)⁻¹) ∧
    (∫ x : ℕ × QgdErrΩ, ‖finiteSumGrad (qgdLocGrad L α0) (W x.1 x.2)‖ ^ 2
        ∂((weightedIndexMeasure T (sgdWeight αw 1)).prod qgdErrMeasure) ≤
      6 * (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 0 ω') - fStar) ∂qgdErrMeasure) /
          (γ * lambdaMinP p Hbar hH Hbar hH * T) +
        (2 * γ * L ^ 2 * ωv * ΔStar / 2) *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) ∧
    (∫ x : ℕ × QgdErrΩ, ‖finiteSumGrad (qgdLocGrad L α0) (W x.1 x.2)‖ ^ 2
        ∂((weightedIndexMeasure T (sgdWeight αw 1)).prod qgdErrMeasure) >
      6 * (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 0 ω') - fStar) ∂qgdErrMeasure) /
          (γ * lambdaMinP p Hbar hH Hbar hH * T) +
        (2 * γ * L * ωv * ΔStar / 2) *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) := by
  dsimp only
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  obtain ⟨hlamMin, hlamMax⟩ := lambdaMinMax_one_two
  have hsmooth := hasLipschitzGrad_qgdLoc 10 1 (by norm_num)
  have hdiss : FunctionDissimilarity (qgdLocObj 10 1) 5 (fun _ ↦ 0) := by
    have hd := functionDissimilarity_qgdLoc (L := 10) (by norm_num) 1
    rwa [show (10 / 2 : ℝ) * 1 ^ 2 = 5 by norm_num] at hd
  have hγ_le : (1 / 20 : ℝ) ≤
      min (1 / (10 * √(((1 : ℝ) / 2) * lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH * (2 : ℕ))))
        ((1 / 10) * (lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH /
          lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH)⁻¹) := by
    rw [hlamMin, hlamMax]
    have hs1 : √(((1 : ℝ) / 2) * 1 * (2 : ℕ)) = 1 := by norm_num
    rw [hs1]
    norm_num
  have hlam : 0 < lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH := by rw [hlamMin]; norm_num
  have hmℱ : ∀ t, qgdErrℱ t ≤ MeasurableSpace.pi := fun _ ↦ (Set.measurable_restrict _).comap_le
  have hξ_m : ∀ t, Measurable (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) :=
    fun t ↦ measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (t, Sum.inr l)
  have hrepaired := qgd_non_cvx hmℱ hsmooth hdiss (by norm_num) one_pos
    (qgdErrIter_measurable 10 1 (1 / 20)) (fun _ _ ↦ memLp_const _)
    (fun t ↦ measurable_pi_apply (t, Sum.inl 0)) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (by norm_num) (by norm_num)
    (fun t ↦ (qgdErr_prob_setup t).1) (fun _ ↦ indepFun_const_right _ _)
    (fun _ ↦ indepFun_const_right _ _)
    hH hH (fun _ ↦ matIntegral_leftProj_const_one _) (fun _ ↦ matIntegral_rightProj_const_one _)
    hξ_m (μ := fun _ _ ↦ Optimization.fairCoinMeasure) (fun t ↦ (qgdErr_prob_setup t).2.1)
    (fun _ ↦ measurable_fairSparsifier) (fun _ _ ↦ isUnbiasedCompressor_fairSparsifier)
    (fun t ↦ (qgdErr_prob_setup t).2.2.1) (fun t ↦ (qgdErr_prob_setup t).2.2.2)
    (fun _ _ ↦ rfl) (T := 2) (by decide) hlam (by norm_num) hγ_le (wneg1 := 1) one_pos
  refine ⟨hsmooth, hdiss, isUnbiasedCompressor_fairSparsifier, hlam, hγ_le, hrepaired, ?_⟩
  let αw : ℝ := (1 / 20 : ℝ) ^ 2 * 10 ^ 2 * ((1 : ℝ) / 2) * lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH
  have hαw : αw = 1 / 8 := by dsimp [αw]; rw [hlamMax]; norm_num
  have hw_nn : ∀ t ∈ Finset.range 2, 0 ≤ sgdWeight αw 1 t := fun t _ ↦
    (sgdWeight_pos (by rw [hαw]; norm_num) one_pos t).le
  have hW_pos : 0 < ∑ t ∈ Finset.range 2, sgdWeight αw 1 t :=
    sum_sgdWeight_pos (by rw [hαw]; norm_num) one_pos (by decide)
  let φ : ℕ → QgdErrΩ → ℝ := fun t ω ↦
    ‖finiteSumGrad (qgdLocGrad 10 1) (qgdErrIter 10 1 (1 / 20) t ω)‖ ^ 2
  have hφ_m : ∀ t, Measurable (φ t) := fun t ↦ by
    dsimp [φ]
    simp_rw [finiteSumGrad_qgdLoc]
    have hWm := (qgdErrIter_measurable 10 1 (1 / 20) t).mono
      ((Set.measurable_restrict _).comap_le) le_rfl
    have heq : (fun ω : QgdErrΩ ↦ ‖(10 : ℝ) • qgdErrIter 10 1 (1 / 20) t ω‖ ^ 2) =
        fun ω ↦ 100 * ‖matToEucl 2 2 (qgdErrIter 10 1 (1 / 20) t ω)‖ ^ 2 := by
      funext ω
      rw [norm_smul, Real.norm_eq_abs, mul_pow, norm_matToEucl]
      norm_num
    rw [heq]
    exact ((continuous_norm.pow 2).measurable.comp
      ((measurable_matToEucl 2 2).comp hWm)).const_mul 100
  have hφ0 : φ 0 = fun _ ↦ 0 := by
    funext ω; simp [φ, qgdErrIter, finiteSumGrad_qgdLoc]
  have hφ1_m : Measurable (fun ω : QgdErrΩ ↦ ‖qgdErrIter 10 1 (1 / 20) 1 ω‖ ^ 2) := by
    have hWm := (qgdErrIter_measurable 10 1 (1 / 20) 1).mono
      ((Set.measurable_restrict _).comap_le) le_rfl
    have heq : (fun ω : QgdErrΩ ↦ ‖qgdErrIter 10 1 (1 / 20) 1 ω‖ ^ 2) =
        fun ω ↦ ‖matToEucl 2 2 (qgdErrIter 10 1 (1 / 20) 1 ω)‖ ^ 2 := by
      funext ω; rw [norm_matToEucl]
    rw [heq]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl 2 2).comp hWm)
  have hφ1_intable : Integrable (φ 1) qgdErrMeasure := by
    have heq : φ 1 = fun ω ↦ 100 * ‖qgdErrIter 10 1 (1 / 20) 1 ω‖ ^ 2 := by
      funext ω
      dsimp [φ]
      rw [finiteSumGrad_qgdLoc, norm_smul, Real.norm_eq_abs, mul_pow]
      norm_num
    rw [heq]
    refine Integrable.const_mul ?_ 100
    refine Integrable.of_bound hφ1_m.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [qgdErrIter_one_eq, Real.norm_of_nonneg (sq_nonneg _), norm_sq_smul_errE0]
    cases ω (0, Sum.inr 0) <;> cases ω (0, Sum.inr 1) <;> norm_num
  have hprod_int : Integrable (fun x : ℕ × QgdErrΩ ↦ φ x.1 x.2)
      ((weightedIndexMeasure 2 (sgdWeight αw 1)).prod qgdErrMeasure) := by
    have hae : AEStronglyMeasurable (fun x : ℕ × QgdErrΩ ↦ φ x.1 x.2)
        ((weightedIndexMeasure 2 (sgdWeight αw 1)).prod qgdErrMeasure) :=
      (measurable_from_prod_countable_right hφ_m).stronglyMeasurable.aestronglyMeasurable
    rw [integrable_prod_iff hae]
    refine ⟨?_, integrable_weightedIndexMeasure 2 _ _⟩
    have hcompl : (weightedIndexMeasure 2 (sgdWeight αw 1)) {t : ℕ | t ≠ 0 ∧ t ≠ 1} = 0 := by
      rw [weightedIndexMeasure_def, Measure.sum_apply _ (MeasurableSet.of_discrete)]
      simp [Fin.sum_univ_two]
    rw [Filter.eventually_iff, mem_ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hcompl
    change ¬ Integrable (fun y ↦ φ t y) qgdErrMeasure at ht
    by_cases h0 : t = 0
    · subst h0; rw [hφ0] at ht; exact absurd (integrable_zero _ _ _) ht
    · by_cases h1 : t = 1
      · subst h1; exact absurd hφ1_intable ht
      · exact ⟨h0, h1⟩
  change ∫ x : ℕ × QgdErrΩ, φ x.1 x.2
      ∂((weightedIndexMeasure 2 (sgdWeight αw 1)).prod qgdErrMeasure) > _
  rw [integral_prod _ hprod_int, integral_weightedIndexMeasure hw_nn hW_pos]
  have hsum2 : ∑ t ∈ Finset.range 2, sgdWeight αw 1 t * ∫ y, φ t y ∂qgdErrMeasure =
      sgdWeight αw 1 0 * (∫ y, φ 0 y ∂qgdErrMeasure) +
      sgdWeight αw 1 1 * (∫ y, φ 1 y ∂qgdErrMeasure) := by
    simp [Finset.sum_range_succ]
  have hsum_w : ∑ t ∈ Finset.range 2, sgdWeight αw 1 t = 136 / 81 := by
    simp [Finset.sum_range_succ, sgdWeight_def, hαw]
    norm_num
  have hint_φ0 : ∫ y, φ 0 y ∂qgdErrMeasure = 0 := by simp [hφ0]
  have hint_φ1 : ∫ y, φ 1 y ∂qgdErrMeasure = 25 / 2 := by
    have heq : φ 1 = fun ω ↦ 100 * ‖qgdErrIter 10 1 (1 / 20) 1 ω‖ ^ 2 := by
      funext ω
      dsimp [φ]
      rw [finiteSumGrad_qgdLoc, norm_smul, Real.norm_eq_abs, mul_pow]
      norm_num
    rw [heq, integral_const_mul, qgdErrIter_one_norm_sq_int]
    norm_num
  have hf0 : (fun ω' : QgdErrΩ ↦
      finiteSumObj (qgdLocObj 10 1) (qgdErrIter 10 1 (1 / 20) 0 ω') - 5) = fun _ ↦ 0 := by
    funext ω'; rw [finiteSumObj_qgdLoc]; simp [qgdErrIter]; norm_num
  have hw1_val : sgdWeight (1 / 8 : ℝ) 1 1 = 64 / 81 := by
    rw [sgdWeight_def]; norm_num
  rw [hsum2, hsum_w, hint_φ0, hint_φ1, hf0, integral_const, probReal_univ, one_smul,
    hlamMin, hlamMax, hαw, hw1_val]
  norm_num

/-- Counterexample to the printed error floor of Theorem `\label{th:B-LORA-QGD-PL}` (Appendix D.1
line 1966 and Table 1 line 154), which omits the heterogeneity factor `Δ*` from
`+ (2 γ L^2 / μ) * (ω / M) * (λ_max^p / λ_min^p)`. Instantiated on `2 × 2` matrices with `M = 2`,
`r = 2`, `B = A = 1` (`λ_min^p = λ_max^p = 1`), `L = 1`, `μ = 1`, `α = 10` (`fStar = 50`,
`fStarLoc = 0`, `Δ* = 50`), `ω = 1`, `γ = 1`, `W⁰ = 0` (`f(W⁰) - fStar = 0`), and `T = 1`: every
hypothesis of `qgd_pl` holds (so the repaired `Δ*` bound holds simultaneously), yet
`𝔼[f(W¹) - fStar] = 25 > 1 = (1 - 1/2)^1 * 0 + (2 * 1 * 1^2 / 1) * (1 / 2)`. -/
theorem erratum_qgd_pl_missing_delta_star :
    let L : ℝ := 1
    let μf : ℝ := 1
    let α0 : ℝ := 10
    let fStar : ℝ := 50
    let fStarLoc : Fin 2 → ℝ := fun _ ↦ 0
    let ΔStar : ℝ := fStar - (2 : ℝ)⁻¹ * ∑ l : Fin 2, fStarLoc l
    let ωv : ℝ := 1
    let γ : ℝ := 1
    let p : ℝ := 1 / 2
    let Hbar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : Hbar.IsHermitian := Matrix.isHermitian_one
    let W := qgdErrIter L α0 γ
    (∀ l : Fin 2, TauCeti.HasLipschitzGrad L (qgdLocObj L α0 l) (qgdLocGrad L α0 l)) ∧
    FunctionDissimilarity (qgdLocObj L α0) fStar fStarLoc ∧
    TauCeti.IsPolyakLojasiewicz μf fStar (finiteSumObj (qgdLocObj L α0))
      (finiteSumGrad (qgdLocGrad L α0)) ∧
    Optimization.IsUnbiasedCompressor (matToEuclOp fairSparsifier)
      Optimization.fairCoinMeasure ωv ∧
    0 < lambdaMinP p Hbar hH Hbar hH ∧
    γ ≤ min (μf / (2 * L ^ 2 * (ωv / 2)) *
        (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)⁻¹)
      (min (2 / (μf * lambdaMinP p Hbar hH Hbar hH))
        ((1 / L) * (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)⁻¹)) ∧
    (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 1 ω') - fStar) ∂qgdErrMeasure ≤
      (1 - (1 / 2) * γ * μf * lambdaMinP p Hbar hH Hbar hH) ^ (1 : ℕ) *
          (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 0 ω') - fStar) ∂qgdErrMeasure) +
        (2 * γ * L ^ 2 * ωv * ΔStar / (μf * 2)) *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) ∧
    (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 1 ω') - fStar) ∂qgdErrMeasure >
      (1 - (1 / 2) * γ * μf * lambdaMinP p Hbar hH Hbar hH) ^ (1 : ℕ) *
          (∫ ω', (finiteSumObj (qgdLocObj L α0) (W 0 ω') - fStar) ∂qgdErrMeasure) +
        (2 * γ * L ^ 2 / μf) * (ωv / 2) *
          (lambdaMaxP p Hbar hH Hbar hH / lambdaMinP p Hbar hH Hbar hH)) := by
  dsimp only
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  obtain ⟨hlamMin, hlamMax⟩ := lambdaMinMax_one_two
  have hsmooth := hasLipschitzGrad_qgdLoc 1 10 (by norm_num)
  have hdiss : FunctionDissimilarity (qgdLocObj 1 10) 50 (fun _ ↦ 0) := by
    have hd := functionDissimilarity_qgdLoc (L := 1) (by norm_num) 10
    rwa [show (1 / 2 : ℝ) * 10 ^ 2 = 50 by norm_num] at hd
  have hpl : TauCeti.IsPolyakLojasiewicz 1 50 (finiteSumObj (qgdLocObj 1 10))
      (finiteSumGrad (qgdLocGrad 1 10)) := by
    refine ⟨one_pos, fun V ↦ ?_⟩
    rw [finiteSumObj_qgdLoc, finiteSumGrad_qgdLoc, one_smul]
    exact ⟨by have hnn := sq_nonneg ‖V‖; linarith, by linarith⟩
  have hγ_le : (1 : ℝ) ≤
      min (1 / (2 * 1 ^ 2 * ((1 : ℝ) / 2)) *
          (lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH / lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH)⁻¹)
        (min (2 / (1 * lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH))
          ((1 / 1) * (lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH /
            lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH)⁻¹)) := by
    rw [hlamMin, hlamMax]; norm_num
  have hlam : 0 < lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH := by rw [hlamMin]; norm_num
  have hmℱ : ∀ t, qgdErrℱ t ≤ MeasurableSpace.pi := fun _ ↦ (Set.measurable_restrict _).comap_le
  have hξ_m : ∀ t, Measurable (fun ω : QgdErrΩ ↦ fun l : Fin 2 ↦ ω (t, Sum.inr l)) :=
    fun t ↦ measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (t, Sum.inr l)
  have hrepaired := qgd_pl hmℱ hsmooth hdiss hpl one_pos one_pos
    (qgdErrIter_measurable 1 10 1) (fun _ _ ↦ memLp_const _)
    (fun t ↦ measurable_pi_apply (t, Sum.inl 0)) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (by norm_num) (by norm_num)
    (fun t ↦ (qgdErr_prob_setup t).1) (fun _ ↦ indepFun_const_right _ _)
    (fun _ ↦ indepFun_const_right _ _)
    hH hH (fun _ ↦ matIntegral_leftProj_const_one _) (fun _ ↦ matIntegral_rightProj_const_one _)
    hξ_m (μ := fun _ _ ↦ Optimization.fairCoinMeasure) (fun t ↦ (qgdErr_prob_setup t).2.1)
    (fun _ ↦ measurable_fairSparsifier) (fun _ _ ↦ isUnbiasedCompressor_fairSparsifier)
    (fun t ↦ (qgdErr_prob_setup t).2.2.1) (fun t ↦ (qgdErr_prob_setup t).2.2.2)
    (fun _ _ ↦ rfl) hlam one_pos hγ_le 1
  refine ⟨hsmooth, hdiss, hpl, isUnbiasedCompressor_fairSparsifier, hlam, hγ_le, hrepaired, ?_⟩
  have hf1 : (fun ω' : QgdErrΩ ↦
      finiteSumObj (qgdLocObj 1 10) (qgdErrIter 1 10 1 1 ω') - 50) =
      fun ω' ↦ (1 / 2 : ℝ) * ‖qgdErrIter 1 10 1 1 ω'‖ ^ 2 := by
    funext ω'
    rw [finiteSumObj_qgdLoc]
    ring
  have hf0 : (fun ω' : QgdErrΩ ↦
      finiteSumObj (qgdLocObj 1 10) (qgdErrIter 1 10 1 0 ω') - 50) = fun _ ↦ 0 := by
    funext ω'
    rw [finiteSumObj_qgdLoc]
    simp [qgdErrIter]
    norm_num
  rw [hf1, integral_const_mul, qgdErrIter_one_norm_sq_int, hf0, integral_const, probReal_univ,
    one_smul, hlamMin, hlamMax]
  norm_num

end Errata2And3QGD

/-! ### Erratum 4: Appendix D.3 `EF21-PL` Stepsize Upper Bound `(1 + √(1 - β)) / (2 μ λ_min^p)` -/

section Erratum4EF21PL

open scoped Matrix.Norms.Frobenius

/-- Deterministic linear contractive compressor `C _ V = (7 / 10) • V` with parameter
`β = 91 / 100` (`1 - β = 9 / 100`, `√(1 - β) = 3 / 10`). -/
def ef21ScaleCompressor (_ : Unit) (V : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (7 / 10 : ℝ) • V

private lemma isContractiveCompressor_ef21Scale :
    Optimization.IsContractiveCompressor (matToEuclOp ef21ScaleCompressor)
      (Measure.dirac ()) (91 / 100 : ℝ) := by
  rw [isContractiveCompressor_matToEuclOp_iff]
  intro W
  refine ⟨fun _ _ ↦ memLp_const _, ?_⟩
  rw [integral_dirac]
  have hsub : (7 / 10 : ℝ) • W - W = (-3 / 10 : ℝ) • W := by
    ext i j; simp; ring
  rw [ef21ScaleCompressor, hsub, norm_smul, Real.norm_eq_abs, mul_pow]
  norm_num

/-- Sample space for the `EF21-PL` counterexample: fair coin sequence on `ℕ`. -/
abbrev Ef21ErrΩ : Type := ℕ → Bool

/-- Infinite product fair-coin probability measure on `Ef21ErrΩ`. -/
def ef21ErrMeasure : Measure Ef21ErrΩ :=
  Measure.infinitePi fun _ ↦ Optimization.fairCoinMeasure

/-- Product probability measure instance for `ef21ErrMeasure`. -/
instance instIsProbabilityMeasure_ef21Err : IsProbabilityMeasure ef21ErrMeasure := by
  rw [ef21ErrMeasure]
  infer_instance

/-- Pre-step σ-algebra generated by coordinates strictly before step `t` on `Ef21ErrΩ`. -/
@[instance_reducible]
def ef21Errℱ (t : ℕ) : MeasurableSpace Ef21ErrΩ :=
  MeasurableSpace.pi.comap ({s : ℕ | s < t} : Set ℕ).domRestrict

/-- Mid-step σ-algebra generated by coordinates up to and including step `t` on `Ef21ErrΩ`. -/
@[instance_reducible]
def ef21Err𝒢 (t : ℕ) : MeasurableSpace Ef21ErrΩ :=
  MeasurableSpace.pi.comap ({s : ℕ | s ≤ t} : Set ℕ).domRestrict

/-- Deterministic trajectory `(W^t, G^t)` for the `EF21-PL` stepsize-sign counterexample
(`Erratum 4`). -/
def ef21ErrWG : ℕ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (0, errE0)
  | t + 1 =>
      let prev := ef21ErrWG t
      let wNext := bernoulliLoraStep (3 / 5 : ℝ) prev.1 true
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) prev.2
      let gNext := ef21LocalGradUpdate id ef21ScaleCompressor prev.2 wNext ()
      (wNext, gNext)

/-- Counterexample to the printed stepsize upper bound `(1 + √(1 - β)) / (2 μ λ_min^p)` in Theorem
`\label{th:B-LORA-EF21-PL}` (Appendix D.3 lines 2225 and 2245). Instantiated on `2 × 2` matrices
over `Measure.infinitePi` with `M = 1`, `r = 2`, `B = A = 1` (`λ_min^p = λ_max^p = 1`),
`f_0 W = ‖W‖_F^2 / 2` (`L = 1`, `μ = 1`, `f* = 0`), `C(V) = (7 / 10) V` (`β = 91 / 100`,
`√(1 - β) = 3 / 10`), `γ = 3 / 5` (which satisfies the printed bound
`3 / 5 ≤ min(7 / (7 + 3√2), 13 / 20)` while violating the sharp bound
`(1 - √(1 - β)) / (2 μ λ_min^p) = 7 / 20`), `W⁰ = 0`, `G_0⁰ = errE0`, and `T = 2`: every process,
measurability, Bernoulli-coin, filtration-independence, smoothness, PL, and contractive-compressor
assumption of `ef21_pl` holds, yet
`𝔼[f(W²) - f*] = 2178 / 15625 > 24 / 175 = (1 - γ μ λ_min^p)^2 Φ₀`. -/
theorem erratum_ef21_pl_stepsize_sign :
    let P : Measure Ef21ErrΩ := ef21ErrMeasure
    let fLoc : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ W ↦ ‖W‖ ^ 2 / 2
    let gradLoc : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ id
    let W : ℕ → Ef21ErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun t _ ↦ (ef21ErrWG t).1
    let G_loc : ℕ → Fin 1 → Ef21ErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun t _ _ ↦ (ef21ErrWG t).2
    let G : ℕ → Ef21ErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun t _ ↦ (ef21ErrWG t).2
    let c : ℕ → Ef21ErrΩ → Bool := fun t ω ↦ ω t
    let B : ℕ → Ef21ErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let A : ℕ → Ef21ErrΩ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let ξ : ℕ → Ef21ErrΩ → (Fin 1 → Unit) := fun _ _ _ ↦ ()
    let Hbar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : Hbar.IsHermitian := Matrix.isHermitian_one
    let L : ℝ := 1
    let μf : ℝ := 1
    let γ : ℝ := 3 / 5
    let p : ℝ := 1 / 2
    let β : ℝ := 91 / 100
    let G0_hat := (1 : ℝ)⁻¹ * ∑ l : Fin 1, ∫ ω', ‖G_loc 0 l ω' - gradLoc l (W 0 ω')‖ ^ 2 ∂P
    (∀ t, ef21Errℱ t ≤ ef21Err𝒢 t) ∧
    (∀ t, ef21Err𝒢 t ≤ MeasurableSpace.pi) ∧
    (∀ l : Fin 1, TauCeti.HasLipschitzGrad L (fLoc l) (gradLoc l)) ∧
    TauCeti.IsPolyakLojasiewicz μf 0 (finiteSumObj fLoc) (finiteSumGrad gradLoc) ∧
    (∀ t, Measurable[ef21Errℱ t] (W t)) ∧
    (∀ t (l : Fin 1), Measurable[ef21Errℱ t] (G_loc t l)) ∧
    (∀ t, Measurable[ef21Err𝒢 t] (W (t + 1))) ∧
    (∀ t, P.map (c t) = bernoulliBoolMeasure p (by norm_num) (by norm_num)) ∧
    (∀ t, Indep (MeasurableSpace.comap (fun ω' ↦ (c t ω', B t ω', A t ω')) inferInstance)
      (ef21Errℱ t) P) ∧
    (∀ t, matIntegral (fun ω' ↦ leftProj (B t ω')) P = Hbar) ∧
    (∀ t, matIntegral (fun ω' ↦ rightProj (A t ω')) P = Hbar) ∧
    (∀ t (l : Fin 1), P.map (fun ω' ↦ ξ t ω' l) = Measure.dirac ()) ∧
    (∀ t (l : Fin 1),
      Indep (MeasurableSpace.comap (fun ω' ↦ ξ t ω' l) inferInstance) (ef21Err𝒢 t) P) ∧
    Optimization.IsContractiveCompressor (matToEuclOp ef21ScaleCompressor)
      (Measure.dirac ()) β ∧
    0 < lambdaMinP p Hbar hH Hbar hH ∧
    γ ≤ min
      (1 / (L * (1 + √(2 * lambdaMaxP p Hbar hH Hbar hH * (1 - β)) / (1 - √(1 - β)))))
      ((1 + √(1 - β)) / (2 * μf * lambdaMinP p Hbar hH Hbar hH)) ∧
    (∀ t ω', W (t + 1) ω' = bernoulliLoraStep γ (W t ω') (c t ω') (B t ω') (A t ω') (G t ω')) ∧
    (∀ t ω', G t ω' = (1 : ℝ)⁻¹ • ∑ l : Fin 1, G_loc t l ω') ∧
    (∀ t (l : Fin 1) ω', G_loc (t + 1) l ω' =
      ef21LocalGradUpdate (gradLoc l) ef21ScaleCompressor (G_loc t l ω')
        (W (t + 1) ω') (ξ t ω' l)) ∧
    (∫ ω', (finiteSumObj fLoc (W 2 ω') - 0) ∂P >
      (1 - γ * μf * lambdaMinP p Hbar hH Hbar hH) ^ (2 : ℕ) *
        ((∫ ω', (finiteSumObj fLoc (W 0 ω') - 0) ∂P) +
          (γ * lambdaMaxP p Hbar hH Hbar hH / (1 - √(1 - β))) * G0_hat)) := by
  dsimp only
  have hH : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
  obtain ⟨hlamMin, hlamMax⟩ := lambdaMinMax_one_two
  have hmℱ_le : ∀ t, ef21Errℱ t ≤ ef21Err𝒢 t := fun t ↦ by
    let incl : ({s : ℕ | s ≤ t} → Bool) → ({s : ℕ | s < t} → Bool) :=
      fun y s ↦ y ⟨s.1, Nat.le_of_lt s.2⟩
    have hincl : Measurable incl := measurable_pi_iff.mpr fun s ↦
      measurable_pi_apply (⟨s.1, Nat.le_of_lt s.2⟩ : {s : ℕ | s ≤ t})
    have hcomp : (({s : ℕ | s < t} : Set ℕ).domRestrict : Ef21ErrΩ → ({s : ℕ | s < t} → Bool)) =
        incl ∘ ({s : ℕ | s ≤ t} : Set ℕ).domRestrict := rfl
    rw [ef21Errℱ, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hincl.comap_le
  have hm𝒢 : ∀ t, ef21Err𝒢 t ≤ MeasurableSpace.pi := fun _ ↦ (Set.measurable_restrict _).comap_le
  have hsmooth : ∀ _ : Fin 1,
      TauCeti.HasLipschitzGrad 1 (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖W‖ ^ 2 / 2) id :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hpl : TauCeti.IsPolyakLojasiewicz 1 0
      (finiteSumObj (fun _ : Fin 1 ↦ fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖W‖ ^ 2 / 2))
      (finiteSumGrad (fun _ : Fin 1 ↦ id)) := by
    refine ⟨one_pos, fun V ↦ ?_⟩
    rw [finiteSumObj_one_quad, finiteSumGrad_one_id]
    exact ⟨by positivity, by linarith⟩
  have hpc : ∀ t, ef21ErrMeasure.map (fun ω : Ef21ErrΩ ↦ ω t) =
      bernoulliBoolMeasure (1 / 2 : ℝ) (by norm_num) (by norm_num) := fun t ↦ by
    rw [ef21ErrMeasure, Measure.infinitePi_map_eval, fairCoinMeasure_eq_bernoulliHalf]
  have hind_sketch : ∀ t, Indep (MeasurableSpace.comap
      (fun ω' : Ef21ErrΩ ↦ (ω' t, (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) inferInstance)
      (ef21Errℱ t) ef21ErrMeasure := fun t ↦ by
    let U : Set ℕ := {t}
    let S : Set ℕ := {s | s < t}
    have hUS : Disjoint U S := by
      rw [Set.disjoint_left]
      intro s hsU hsS
      rw [Set.mem_singleton_iff] at hsU
      subst hsU
      exact Nat.lt_irrefl _ hsS
    have hindUS := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ Optimization.fairCoinMeasure) hUS
    change Indep (MeasurableSpace.pi.comap U.domRestrict) (ef21Errℱ t) ef21ErrMeasure at hindUS
    let ψ : (U → Bool) → Bool × Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ (y ⟨t, rfl⟩, 1, 1)
    have hψ : Measurable ψ :=
      (measurable_pi_apply _).prodMk (measurable_const.prodMk measurable_const)
    have hle : MeasurableSpace.comap
        (fun ω' : Ef21ErrΩ ↦ (ω' t, (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) inferInstance ≤
        MeasurableSpace.pi.comap U.domRestrict := by
      have heq : (fun ω' : Ef21ErrΩ ↦ (ω' t, (1 : Matrix (Fin 2) (Fin 2) ℝ),
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) = ψ ∘ U.domRestrict := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_left hindUS hle
  have hξ_map : ∀ _t : ℕ, ∀ _l : Fin 1,
      ef21ErrMeasure.map (fun _ : Ef21ErrΩ ↦ ()) = Measure.dirac () := fun _ _ ↦ by
    rw [Measure.map_const, measure_univ, one_smul]
  have hind_ef21 : ∀ t (_l : Fin 1),
      Indep (MeasurableSpace.comap (fun _ : Ef21ErrΩ ↦ ()) inferInstance)
        (ef21Err𝒢 t) ef21ErrMeasure := fun t _ ↦ by
    have hbot : MeasurableSpace.comap (fun _ : Ef21ErrΩ ↦ ())
        (inferInstance : MeasurableSpace Unit) = ⊥ := by
      ext s
      rw [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
      constructor
      · rintro ⟨u, _, rfl⟩
        by_cases hu : () ∈ u
        · exact Or.inr (Set.eq_univ_of_forall fun _ ↦ hu)
        · exact Or.inl (Set.eq_empty_of_forall_notMem fun _ ↦ hu)
      · rintro (rfl | rfl)
        · exact ⟨∅, MeasurableSet.empty, rfl⟩
        · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
    rw [hbot]
    exact indep_bot_left (ef21Err𝒢 t)
  have hs_beta : √(1 - (91 / 100 : ℝ)) = 3 / 10 := by
    rw [show 1 - (91 / 100 : ℝ) = (3 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_le : (3 / 5 : ℝ) ≤ min
      (1 / (1 * (1 + √(2 * lambdaMaxP (1 / 2 : ℝ) 1 hH 1 hH * (1 - (91 / 100 : ℝ))) /
        (1 - √(1 - (91 / 100 : ℝ))))))
      ((1 + √(1 - (91 / 100 : ℝ))) /
        (2 * 1 * lambdaMinP (1 / 2 : ℝ) 1 hH 1 hH)) := by
    rw [hlamMin, hlamMax, hs_beta]
    refine le_min ?_ (by norm_num)
    have hnum : 2 * (1 : ℝ) * (1 - 91 / 100) = 9 / 50 := by norm_num
    rw [hnum]
    have hs_ub : √(9 / 50 : ℝ) ≤ 7 / 15 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hden_pos : 0 < 1 * (1 + √(9 / 50 : ℝ) / (1 - 3 / 10)) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hdiv_le : √(9 / 50 : ℝ) / (1 - 3 / 10) ≤ (7 / 15) / (1 - 3 / 10) :=
      div_le_div_of_nonneg_right hs_ub (by norm_num)
    linarith
  have hstep_w : ∀ t (ω' : Ef21ErrΩ),
      (ef21ErrWG (t + 1)).1 = bernoulliLoraStep (3 / 5 : ℝ) (ef21ErrWG t).1 (ω' t) 1 1
        (ef21ErrWG t).2 := fun t ω' ↦ by
    change bernoulliLoraStep (3 / 5 : ℝ) (ef21ErrWG t).1 true 1 1 (ef21ErrWG t).2 = _
    rw [bernoulliLoraStep_one_two, bernoulliLoraStep_one_two]
  have havg_g : ∀ t (_ω' : Ef21ErrΩ),
      (ef21ErrWG t).2 = (1 : ℝ)⁻¹ • ∑ _l : Fin 1, (ef21ErrWG t).2 := fun _ _ ↦ by
    simp
  have hstep_g : ∀ t (_l : Fin 1) (_ω' : Ef21ErrΩ),
      (ef21ErrWG (t + 1)).2 =
        ef21LocalGradUpdate id ef21ScaleCompressor (ef21ErrWG t).2 (ef21ErrWG (t + 1)).1 () :=
    fun _ _ _ ↦ rfl
  refine ⟨hmℱ_le, hm𝒢, hsmooth, hpl, fun _ ↦ measurable_const, fun _ _ ↦ measurable_const,
    fun _ ↦ measurable_const, hpc, hind_sketch,
    fun _ ↦ matIntegral_leftProj_const_one _, fun _ ↦ matIntegral_rightProj_const_one _,
    hξ_map, hind_ef21, isContractiveCompressor_ef21Scale, by rw [hlamMin]; norm_num,
    hγ_le, hstep_w, havg_g, hstep_g, ?_⟩
  have hW1 : (ef21ErrWG 1).1 = (-3 / 5 : ℝ) • errE0 := by
    change bernoulliLoraStep (3 / 5 : ℝ) 0 true 1 1 errE0 = _
    rw [bernoulliLoraStep_one_two]
    ext i j; simp; ring
  have hG1 : (ef21ErrWG 1).2 = (-3 / 25 : ℝ) • errE0 := by
    change ef21LocalGradUpdate id ef21ScaleCompressor errE0 (ef21ErrWG 1).1 () = _
    rw [hW1, ef21LocalGradUpdate_def, ef21ScaleCompressor, id_eq]
    ext i j; simp; ring
  have hW2 : (ef21ErrWG 2).1 = (-66 / 125 : ℝ) • errE0 := by
    change bernoulliLoraStep (3 / 5 : ℝ) (ef21ErrWG 1).1 true 1 1 (ef21ErrWG 1).2 = _
    rw [bernoulliLoraStep_one_two, hW1, hG1]
    ext i j; simp; ring
  simp_rw [finiteSumObj_one_quad]
  have hW2_val : ‖(ef21ErrWG 2).1‖ ^ 2 / 2 - 0 = 2178 / 15625 := by
    rw [hW2, norm_sq_smul_errE0]; norm_num
  have hW0_val : ‖(ef21ErrWG 0).1‖ ^ 2 / 2 - 0 = 0 := by
    change ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 / 2 - 0 = 0
    simp
  have hG0_val : ‖(ef21ErrWG 0).2 - id (ef21ErrWG 0).1‖ ^ 2 = 1 := by
    change ‖errE0 - 0‖ ^ 2 = 1
    rw [sub_zero, ← one_smul ℝ errE0, norm_sq_smul_errE0]
    norm_num
  simp only [hW2_val, hW0_val, hG0_val, Fin.sum_univ_one, integral_const, probReal_univ,
    one_smul, hlamMin, hlamMax, hs_beta]
  norm_num

end Erratum4EF21PL

end Papers.arxiv_2508_03820
