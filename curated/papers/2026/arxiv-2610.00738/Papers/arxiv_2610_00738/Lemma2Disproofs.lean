/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don Li, "Q-MINO: A Minimal-Norm Method for
   Quantization-Aware Training", arXiv:2610.00738, https://arxiv.org/abs/2610.00738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00738.Feasibility
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Refutation of Lemma 2 (Subgradient Tracking & Quantized Drift Bound)

Proves under standard Lean axioms alone that Lemma 2 (`ARXIVqmino.tex:240-246`, Appendix A proof
`ARXIVqmino.tex:369-407`) is false under **both** readings of the Section 3.1 stochastic
assumptions while satisfying every Section 2, Section 3.1, KL, stepsize, and bounded-iterate
hypothesis:

* `Papers.arxiv_2610_00738.lemma2_ste_reading_disproof`: Appendix A (`HasBoundedSteMismatch`)
  reading with `H = EuclideanSpace ℝ (Fin 1)`, `f(x) = ‖x‖²/2`, `r = 0`, `m = 1`, `β = 4/5`,
  `η_k = 1/2`, fair i.i.d. coin noises `ξ_k = ±e₁`. For every `k ≥ 3` and every `C : ℝ`, both
  unconditional and conditional tracking errors strictly exceed `(1 - β) σ² + 2 δ² + C L² · 0`,
  despite `‖x_k(ω)‖ ≤ 22` uniformly over all `k, ω`.
* `Papers.arxiv_2610_00738.lemma2_ema_reading_disproof`: literal Section 3.1
  (`HasBoundedEmaMismatch`) reading with `r = ι_{0}`, `m = 1`, `β = 1/2`, `x_k = 0`, failing for
  all `k : ℕ` and all `C : ℝ`.

Also exports shared 1D Euclidean and `m = 1` Q-MINO trajectory constructors reused across the
companion refutations in `Lemma4Disproofs` and `Theorem5Disproof`.

## Source correspondence

* `ARXIVqmino.tex:240-246` (Lemma 2) and `ARXIVqmino.tex:369-407` (Appendix A proof):
  `lemma2_ste_reading_disproof`, `lemma2_ema_reading_disproof`.
-/

public section

namespace Papers.arxiv_2610_00738

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators NNReal

section SharedWitnessHelpers

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private def u1 : E1 := WithLp.toLp 2 ![1]

private def floorQ {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (Int.floor (v i) : ℝ)

private lemma norm_u1 : ‖u1‖ = 1 := by
  have hsq : ‖u1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u1]
  nlinarith [norm_nonneg u1]

private lemma norm_smul_u1 (c : ℝ) : ‖c • u1‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_u1, mul_one]

private lemma norm_sq_smul_u1 (c : ℝ) : ‖c • u1‖ ^ 2 = c ^ 2 := by
  rw [norm_smul_u1, sq_abs]

/-- On any real inner product space, `prox_{τ 0}(x) = x`. -/
theorem proximalMap_zero_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (τ : ℝ≥0) (x : H) :
    TauCeti.proximalMap (0 : H → EReal) τ x = x := by
  simpa using
    (TauCeti.proxGradStep_def (0 : H → H) (0 : H → EReal) τ x).symm.trans
      (TauCeti.proxGradStep_zero_regularizer (0 : H → H) τ x)

/-- Every trajectory with `m = 1`, `T_FW = 1`, EMA recurrence `gBar k = emaGrad β gHat k`,
`d k = gBar k`, and `x (k + 1) = prox_{η_k r}(x_k - η_k d_k)` satisfies `IsQMinoTrajectory`
with the unique simplex weight `α k = fallbackWeight 1 k Nat.one_pos`. -/
theorem isQMinoTrajectory_one_bundle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H → H) (r : H → EReal) (η : ℕ → ℝ) (β lam ρ epsZ : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 ≤ lam) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (heps : 0 < epsZ) (hη : ∀ k, 0 < η k)
    (x gHat gBar d : ℕ → H)
    (hgBar : ∀ k, gBar k = emaGrad β gHat k)
    (hd : ∀ k, d k = gBar k)
    (hx : ∀ k, x (k + 1) = TauCeti.proximalMap r (Real.toNNReal (η k)) (x k - η k • d k)) :
    IsQMinoTrajectory Q r η 1 1 β lam ρ epsZ x gHat gBar d
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := by
  rw [isQMinoTrajectory_iff]
  refine ⟨Nat.one_pos, hβ0, hβ1, hlam, hρ0, hρ1, heps, hη, hgBar, fun k ↦ ?_,
    fun k ↦ by rw [hd k, bundleDirection_fallbackWeight], hx⟩
  let w := fallbackWeight 1 k Nat.one_pos
  have hw_eq : ∀ u ∈ alignmentDomain 1 gBar ρ k, u = w := by
    intro u hu
    rw [mem_alignmentDomain_iff] at hu
    have hlen : bundleLen 1 k = 1 := bundleLen_one k
    have hi0 : (⟨0, bundleLen_pos Nat.one_pos k⟩ : Fin (bundleLen 1 k)) =
        ⟨bundleLen 1 k - 1, Nat.sub_lt (bundleLen_pos Nat.one_pos k) Nat.one_pos⟩ :=
      Fin.ext (by simp [hlen])
    have hu0 : u ⟨bundleLen 1 k - 1, Nat.sub_lt (bundleLen_pos Nat.one_pos k) Nat.one_pos⟩ =
        1 := by
      calc u ⟨bundleLen 1 k - 1, Nat.sub_lt (bundleLen_pos Nat.one_pos k) Nat.one_pos⟩
          = ∑ i : Fin (bundleLen 1 k), u i := by
            symm
            refine Finset.sum_eq_single _ ?_ ?_
            · intro j _ hj
              exact absurd (Fin.ext (by have hj2 := j.2; omega)) hj
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
        _ = 1 := hu.2.1
    ext i
    have hi : i = ⟨bundleLen 1 k - 1, Nat.sub_lt (bundleLen_pos Nat.one_pos k) Nat.one_pos⟩ :=
      Fin.ext (by have hi2 := i.2; omega)
    subst hi
    rw [hu0]
    simp [w, fallbackWeight_def]
  have hfw : IsInnerFrankWolfeSeq 1 gBar (fun i ↦ Q (x i)) epsZ lam ρ k 1 w (fun _ ↦ w) := by
    rw [isInnerFrankWolfeSeq_def]
    refine ⟨rfl, fun t ht ↦ ⟨w, ?_, by module⟩⟩
    rw [isInnerLMO_def]
    refine ⟨fallbackWeight_mem_alignmentDomain 1 gBar hρ1 k Nat.one_pos, fun u hu ↦ ?_⟩
    rw [hw_eq u hu]
  cases k with
  | zero => exact ⟨fun _ ↦ w, hfw, rfl⟩
  | succ k' =>
    refine ⟨fun _ ↦ w, ?_, rfl⟩
    simpa [warmStartWeight_one] using hfw

/-- The quadratic model `f(v) = ‖v‖² / 2` with zero regularizer `r = 0` satisfies
`IsCompositeModel f id 0 1 0`. -/
theorem isCompositeModel_halfNormSq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsCompositeModel (fun v : H ↦ ‖v‖ ^ 2 / 2) id (0 : H → EReal) 1 0 := by
  rw [isCompositeModel_iff]
  refine ⟨one_pos, TauCeti.hasLipschitzGrad_half_norm_sq, ?_, ?_, ?_, fun v ↦ ?_⟩
  · exact TauCeti.isProper_coe (fun _ : H ↦ (0 : ℝ))
  · exact continuous_const.lowerSemicontinuous
  · have hepi : {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} =
        Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext p
      simp
    rw [hepi]
    exact convex_univ.prod (convex_Ici 0)
  · rw [TauCeti.erealCompositeObj_zero_right]
    exact EReal.coe_le_coe_iff.2 (div_nonneg (sq_nonneg _) zero_le_two)

/-- `Φ(v) = (‖v‖² / 2 : EReal)` satisfies `IsSubdiffKLFun` globally and `HasKLPropertyAt`
at `0`. -/
theorem isSubdiffKLFun_halfNormSq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    VariationalAnalysis.IsSubdiffKLFun
        (TauCeti.erealCompositeObj (fun v : H ↦ ‖v‖ ^ 2 / 2) (0 : H → EReal)) ∧
      HasKLPropertyAt
        (TauCeti.erealCompositeObj (fun v : H ↦ ‖v‖ ^ 2 / 2) (0 : H → EReal)) 0 := by
  have hPhi : TauCeti.erealCompositeObj (fun v : H ↦ ‖v‖ ^ 2 / 2) (0 : H → EReal) =
      fun v : H ↦ ((‖v‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext v
    exact TauCeti.erealCompositeObj_zero_right _ v
  have hfderiv : ∀ v : H,
      HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2 / 2) (innerSL ℝ v) v := fun v ↦ by
    have hd := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_smul (1 / 2 : ℝ)
    convert hd using 1
    · ext w; simp [smul_eq_mul]; ring
    · ext w; simp
  have hKL : VariationalAnalysis.IsSubdiffKLFun
      (TauCeti.erealCompositeObj (fun v : H ↦ ‖v‖ ^ 2 / 2) (0 : H → EReal)) := by
    rw [hPhi]
    intro xStar _
    have hnormsq : ContDiff ℝ 1 (fun w : H ↦ ‖w‖ ^ 2 / 2) :=
      (contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : H ↦ ‖w‖ ^ 2)).div_const 2
    by_cases hx0 : xStar = 0
    · subst hx0
      refine ⟨by simp, by simp, Set.univ, Filter.univ_mem, 1,
        TauCeti.lojasiewiczProfile 1 (1 / 2), ?_⟩
      refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
        ⟨by norm_num, by norm_num⟩, fun v _ _ _ hv ξ hξ ↦ ?_⟩
      simp only [EReal.toReal_coe, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, zero_add, mem_Ioo, sub_zero] at hv ⊢
      have hsing := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (E := H) (x := v) hnormsq.contDiffAt
      rw [hsing, mem_singleton_iff] at hξ
      have hξ_eq : ξ = innerSL ℝ v := by rw [hξ]; exact (hfderiv v).fderiv
      rw [hξ_eq, innerSL_apply_norm, TauCeti.deriv_lojasiewiczProfile (by norm_num) hv.1]
      have hv_pos : 0 < ‖v‖ := by
        have : 0 < ‖v‖ ^ 2 := by linarith [hv.1]
        rw [sq_pos_iff] at this
        exact norm_pos_iff.2 (norm_ne_zero_iff.1 this)
      have hpow : (‖v‖ ^ 2 / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * ‖v‖⁻¹ := by
        have hnonneg : 0 ≤ ‖v‖ ^ 2 / 2 := by positivity
        rw [Real.rpow_neg hnonneg, div_eq_mul_inv,
          show (‖v‖ ^ 2 * (2 : ℝ)⁻¹) ^ (1 / 2 : ℝ) =
            (‖v‖ ^ 2) ^ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (1 / 2 : ℝ) by
            exact Real.mul_rpow (sq_nonneg _) (by positivity),
          mul_inv, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm,
          Real.sqrt_eq_rpow]
      rw [hpow, one_mul, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
      have hs2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have hfd := hfderiv xStar
      refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hnormsq.contDiffAt,
        mem_singleton_iff, hfd.fderiv]
      intro h0
      have hval := congrArg (fun ξ : H →L[ℝ] ℝ ↦ ξ xStar) h0
      rw [zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq] at hval
      exact hx0 (norm_eq_zero.1 (sq_eq_zero_iff.1 hval.symm))
  refine ⟨hKL, ?_⟩
  rw [hasKLPropertyAt_iff]
  refine hKL 0 ?_
  rw [hPhi]
  have hcd : ContDiffAt ℝ 1 (fun w : H ↦ ‖w‖ ^ 2 / 2) 0 :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun w : H ↦ ‖w‖ ^ 2)).div_const 2).contDiffAt
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd]
  exact Set.singleton_nonempty _

end SharedWitnessHelpers

/-! ### Lemma 2 counterexample under the Appendix A (`HasBoundedSteMismatch`) reading -/

section Lemma2SteDisproof

private noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private lemma fairCoin_isProb : IsProbabilityMeasure fairCoin := by
  dsimp only [fairCoin]
  infer_instance

private def stepPair (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 * p.1 - 1 / 2 * p.2, 2 / 5 * p.1 + 6 / 5 * p.2)

private def vecStep : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | r + 1 => stepPair (vecStep r)

private def lyapPair (p : ℝ × ℝ) : ℝ :=
  let u := 2 / 5 * p.1 + 6 / 5 * p.2
  let v := p.2
  u ^ 2 - 17 / 10 * u * v + 4 / 5 * v ^ 2

private lemma lyapPair_stepPair (p : ℝ × ℝ) : lyapPair (stepPair p) = 4 / 5 * lyapPair p := by
  simp only [lyapPair, stepPair]
  ring

private lemma lyapPair_vecStep (r : ℕ) : lyapPair (vecStep r) = (4 / 5 : ℝ) ^ r * (1 / 5) := by
  induction r with
  | zero => simp [vecStep, lyapPair]; norm_num
  | succ r ih =>
    rw [vecStep, lyapPair_stepPair, ih]
    ring

private lemma vecStep_fst_abs_le (r : ℕ) : |(vecStep r).1| ≤ 11 * (9 / 10 : ℝ) ^ r := by
  have hlyap : lyapPair (vecStep r) ≤ (81 / 100 : ℝ) ^ r * (1 / 5) := by
    rw [lyapPair_vecStep]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by norm_num)
  let a := (vecStep r).1
  let b := (vecStep r).2
  let u := 2 / 5 * a + 6 / 5 * b
  have hb_sq : 31 / 400 * b ^ 2 ≤ lyapPair (vecStep r) := by
    have hsq : 0 ≤ (u - 17 / 20 * b) ^ 2 := sq_nonneg _
    change 31 / 400 * b ^ 2 ≤ u ^ 2 - 17 / 10 * u * b + 4 / 5 * b ^ 2
    linarith
  have hu_sq : 31 / 320 * u ^ 2 ≤ lyapPair (vecStep r) := by
    have hsq : 0 ≤ 4 / 5 * (b - 17 / 16 * u) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    change 31 / 320 * u ^ 2 ≤ u ^ 2 - 17 / 10 * u * b + 4 / 5 * b ^ 2
    linarith
  have hb_abs : |b| ≤ 2 * (9 / 10 : ℝ) ^ r := by
    have h1 : b ^ 2 ≤ (2 * (9 / 10 : ℝ) ^ r) ^ 2 := by
      have hp : (81 / 100 : ℝ) ^ r = ((9 / 10 : ℝ) ^ r) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow_nn : 0 ≤ ((9 / 10 : ℝ) ^ r) ^ 2 := sq_nonneg _
      nlinarith
    exact abs_le.2 (abs_le_of_sq_le_sq' h1 (by positivity))
  have hu_abs : |u| ≤ 2 * (9 / 10 : ℝ) ^ r := by
    have h1 : u ^ 2 ≤ (2 * (9 / 10 : ℝ) ^ r) ^ 2 := by
      have hp : (81 / 100 : ℝ) ^ r = ((9 / 10 : ℝ) ^ r) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow_nn : 0 ≤ ((9 / 10 : ℝ) ^ r) ^ 2 := sq_nonneg _
      nlinarith
    exact abs_le.2 (abs_le_of_sq_le_sq' h1 (by positivity))
  have ha_eq : a = 5 / 2 * u - 3 * b := by
    dsimp only [u]; ring
  calc |a| = |5 / 2 * u - 3 * b| := by rw [ha_eq]
    _ ≤ |5 / 2 * u| + |3 * b| := abs_sub _ _
    _ = 5 / 2 * |u| + 3 * |b| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 5 / 2 * (2 * (9 / 10 : ℝ) ^ r) + 3 * (2 * (9 / 10 : ℝ) ^ r) := by
        gcongr
    _ = 11 * (9 / 10 : ℝ) ^ r := by ring

private lemma sum_vecStep_snd_sq_ge_three {k : ℕ} (hk : 3 ≤ k) :
    (1 / 5 : ℝ) < (1 / 25 : ℝ) * ∑ r ∈ Finset.range (k + 1), (vecStep r).2 ^ 2 := by
  have hsub : Finset.range 4 ⊆ Finset.range (k + 1) :=
    Finset.range_mono (by omega : 4 ≤ k + 1)
  have hle : ∑ r ∈ Finset.range 4, (vecStep r).2 ^ 2 ≤
      ∑ r ∈ Finset.range (k + 1), (vecStep r).2 ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have h4 : ∑ r ∈ Finset.range 4, (vecStep r).2 ^ 2 = 330969 / 62500 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hv0 : vecStep 0 = (0, 1) := rfl
    have hv1 : vecStep 1 = (-1 / 2, 6 / 5) := by simp [vecStep, stepPair]; norm_num
    have hv2 : vecStep 2 = (-17 / 20, 31 / 25) := by simp [vecStep, stepPair]; norm_num
    have hv3 : vecStep 3 = (-209 / 200, 287 / 250) := by simp [vecStep, stepPair]; norm_num
    rw [hv0, hv1, hv2, hv3]
    norm_num
  linarith

private lemma sum_nine_tenths_le (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ r ≤ 10 := by
  have hpow : ∑ r ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ r =
      10 * (1 - (9 / 10 : ℝ) ^ (k + 1)) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hpow]
  have hp : 0 ≤ (9 / 10 : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) _
  linarith

/-- **Refutation of Lemma 2 (`ARXIVqmino.tex:240-246`, Appendix A `HasBoundedSteMismatch`
reading)**: even on `H = EuclideanSpace ℝ (Fin 1)` with `f(x) = ‖x‖²/2` (`L = 1`, `r = 0`,
global KL), `m = 1`, `T_FW = 1`, `ρ = 1`, `β = 4/5 ∈ (0, 1)`, `η_k = 1/2 ≤ ρ/(2L)`, uniformly
bounded iterates (`‖x_k(ω)‖ ≤ 22`), and exact i.i.d. zero-mean bounded-variance noise
(`δ = 0, σ = 1`), both the unconditional and conditional tracking errors strictly exceed
`(1 - β) σ² + 2 δ² + C L² ∑_{j ∈ ℬ_k} ‖x_k - x_j‖²` for every `k ≥ 3` and every `C : ℝ`. -/
theorem lemma2_ste_reading_disproof :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (r : EuclideanSpace ℝ (Fin 1) → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
      (β lam ρ epsZ L ΦStar δ σ : ℝ)
      (x gHat gBar d : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (α : (k : ℕ) → Ω → Fin (bundleLen m k) → ℝ),
      0 < m ∧ 0 < T_FW ∧ 0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ k, η k ≤ ρ / (2 * L)) ∧ (∀ k, η (k + 1) ≤ η k) ∧
      (∃ D : ℝ, ∀ k ω, ‖x k ω‖ ≤ D) ∧
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedSteMismatch μ gradf x gHat δ σ ∧
      (∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω)) ∧
      (∀ k : ℕ, 3 ≤ k → ∀ C : ℝ,
        (1 - β) * σ ^ 2 + 2 * δ ^ 2 +
          C * L ^ 2 * ∫ ω, ∑ j ∈ bundleSet m k, ‖x k ω - x j ω‖ ^ 2 ∂μ <
            ∫ ω, ‖gBar k ω - gradf (x k ω)‖ ^ 2 ∂μ ∧
        ¬ (μ[fun ω ↦ ‖gBar k ω - gradf (x k ω)‖ ^ 2 |
              MeasurableSpace.comap (x k) inferInstance] ≤ᵐ[μ]
            fun ω ↦ (1 - β) * σ ^ 2 + 2 * δ ^ 2 +
              C * L ^ 2 * ∑ j ∈ bundleSet m k, ‖x k ω - x j ω‖ ^ 2)) := by
  let Ω := ℕ → Bool
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ fairCoin)
  have : IsProbabilityMeasure μ := inferInstance
  let s : ℕ → Ω → ℝ := fun j ω ↦ if ω j then 1 else -1
  let xCoord : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j ∈ Finset.range (k + 1), (1 / 5 : ℝ) * s j ω * (vecStep (k - j)).1
  let eCoord : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j ∈ Finset.range (k + 1), (1 / 5 : ℝ) * s j ω * (vecStep (k - j)).2
  let x : ℕ → Ω → E1 := fun k ω ↦ xCoord k ω • u1
  let eErr : ℕ → Ω → E1 := fun k ω ↦ eCoord k ω • u1
  let gHat : ℕ → Ω → E1 := fun k ω ↦ x k ω + (s k ω) • u1
  let gBar : ℕ → Ω → E1 := fun k ω ↦ x k ω + eErr k ω
  let f : E1 → ℝ := fun v ↦ ‖v‖ ^ 2 / 2
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  have hs_meas : ∀ j, Measurable (s j) := fun j ↦
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply j)
  have hxCoord_meas : ∀ k, Measurable (xCoord k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ ((measurable_const.mul (hs_meas j)).mul measurable_const)
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦ (hxCoord_meas k).smul measurable_const
  have hs_sq : ∀ j ω, s j ω ^ 2 = 1 := fun j ω ↦ by
    dsimp only [s]; cases ω j <;> norm_num
  have hs_abs : ∀ j ω, |s j ω| = 1 := fun j ω ↦ by
    dsimp only [s]; cases ω j <;> norm_num
  have hx_zero : ∀ ω, x 0 ω = 0 := fun ω ↦ by
    simp [x, xCoord, vecStep]
  have he_zero : ∀ ω, eErr 0 ω = ((1 / 5 : ℝ) * s 0 ω) • u1 := fun ω ↦ by
    simp [eErr, eCoord, vecStep]
  have hx_step : ∀ k ω, x (k + 1) ω = x k ω - (1 / 2 : ℝ) • gBar k ω := fun k ω ↦ by
    have hcoeff : xCoord (k + 1) ω = 1 / 2 * xCoord k ω - 1 / 2 * eCoord k ω := by
      dsimp only [xCoord, eCoord]
      rw [Finset.sum_range_succ, Nat.sub_self]
      have h0 : (vecStep 0).1 = 0 := rfl
      rw [h0, mul_zero, add_zero]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, vecStep, stepPair]
      dsimp only
      ring
    dsimp only [x, gBar, eErr]
    rw [hcoeff]
    module
  have hgBar_ema : ∀ k ω, gBar k ω = emaGrad (4 / 5) (fun i ↦ gHat i ω) k := by
    intro k ω
    induction k with
    | zero =>
      rw [emaGrad_zero]
      dsimp only [gBar, gHat]
      rw [hx_zero, he_zero, zero_add, zero_add]
      module
    | succ k ih =>
      rw [emaGrad_succ, ← ih]
      have he_coeff : eCoord (k + 1) ω =
          2 / 5 * xCoord k ω + 6 / 5 * eCoord k ω + 1 / 5 * s (k + 1) ω := by
        dsimp only [eCoord, xCoord]
        rw [Finset.sum_range_succ, Nat.sub_self]
        have h0 : (vecStep 0).2 = 1 := rfl
        rw [h0, mul_one]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, vecStep, stepPair]
        dsimp only
        ring
      dsimp only [gBar, gHat, x, eErr]
      have hx_c : xCoord (k + 1) ω = 1 / 2 * xCoord k ω - 1 / 2 * eCoord k ω := by
        dsimp only [xCoord, eCoord]
        rw [Finset.sum_range_succ, Nat.sub_self]
        have h0 : (vecStep 0).1 = 0 := rfl
        rw [h0, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, vecStep, stepPair]
        dsimp only
        ring
      rw [he_coeff, hx_c]
      module
  have htraj : ∀ ω, IsQMinoTrajectory floorQ (0 : E1 → EReal) η 1 1 (4 / 5) 1 1 1
      (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ gBar k ω)
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := fun ω ↦ by
    refine isQMinoTrajectory_one_bundle floorQ 0 η (4 / 5) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
      (fun _ ↦ by norm_num) (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω)
      (fun k ↦ gBar k ω) (fun k ↦ hgBar_ema k ω) (fun _ ↦ rfl) fun k ↦ ?_
    rw [proximalMap_zero_eq]
    exact hx_step k ω
  have hx_bound : ∀ k ω, ‖x k ω‖ ≤ 22 := fun k ω ↦ by
    dsimp only [x]
    rw [norm_smul_u1]
    calc |xCoord k ω|
        = |∑ j ∈ Finset.range (k + 1), (1 / 5 : ℝ) * s j ω * (vecStep (k - j)).1| := rfl
      _ ≤ ∑ j ∈ Finset.range (k + 1), |(1 / 5 : ℝ) * s j ω * (vecStep (k - j)).1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), (11 / 5 : ℝ) * (9 / 10 : ℝ) ^ (k - j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), hs_abs j ω, mul_one]
          calc (1 / 5 : ℝ) * |(vecStep (k - j)).1|
              ≤ 1 / 5 * (11 * (9 / 10 : ℝ) ^ (k - j)) :=
                mul_le_mul_of_nonneg_left (vecStep_fst_abs_le (k - j)) (by norm_num)
            _ = 11 / 5 * (9 / 10 : ℝ) ^ (k - j) := by ring
      _ = (11 / 5 : ℝ) * ∑ j ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ (k - j) := by
          rw [Finset.mul_sum]
      _ = (11 / 5 : ℝ) * ∑ r ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ r := by
          congr 1
          exact Finset.sum_range_reflect (fun r ↦ (9 / 10 : ℝ) ^ r) (k + 1)
      _ ≤ 11 / 5 * 10 := mul_le_mul_of_nonneg_left (sum_nine_tenths_le k) (by norm_num)
      _ = 22 := by norm_num
  have hindep_coord : ProbabilityTheory.iIndepFun (fun (j : ℕ) (ω : Ω) ↦ ω j) μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  have hs_int : ∀ j, Integrable (s j) μ := fun j ↦
    ⟨(hs_meas j).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using (hs_abs j ω).le)⟩
  let gSign : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hgSign_meas : Measurable gSign := measurable_of_finite gSign
  have hs_mean : ∀ j, ∫ ω, s j ω ∂μ = 0 := fun j ↦ by
    have hg_meas : StronglyMeasurable gSign := hgSign_meas.stronglyMeasurable
    have hmap : (μ.map fun ω ↦ ω j) = fairCoin := Measure.infinitePi_map_eval _ j
    calc ∫ ω, s j ω ∂μ
        = ∫ b, gSign b ∂(μ.map fun ω ↦ ω j) :=
          (MeasureTheory.integral_map_of_stronglyMeasurable
            (φ := fun ω : Ω ↦ ω j) (measurable_pi_apply j) hg_meas).symm
      _ = ∫ b, gSign b ∂fairCoin := by rw [hmap]
      _ = ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) • gSign true +
          (1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) • gSign false := by
          simpa [fairCoin] using ProbabilityTheory.integral_bernoulliMeasure true false
            ⟨1 / 2, by norm_num, by norm_num⟩ gSign
      _ = 0 := by simp [gSign]; norm_num
  have hs_indep : ∀ {i j : ℕ}, i ≠ j → IndepFun (s i) (s j) μ := fun {i j} hij ↦ by
    change (gSign ∘ fun ω ↦ ω i) ⟂ᵢ[μ] (gSign ∘ fun ω ↦ ω j)
    exact (hindep_coord.indepFun hij).comp hgSign_meas hgSign_meas
  have hs_cov : ∀ {i j : ℕ}, i ≠ j → ∫ ω, s i ω * s j ω ∂μ = 0 := fun {i j} hij ↦ by
    rw [(hs_indep hij).integral_fun_mul_eq_mul_integral (hs_meas i).aestronglyMeasurable
      (hs_meas j).aestronglyMeasurable, hs_mean i, hs_mean j, mul_zero]
  have hs_sq_int : ∀ j, ∫ ω, s j ω * s j ω ∂μ = 1 := fun j ↦ by
    have h1 : (fun ω ↦ s j ω * s j ω) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [← sq, hs_sq j ω]
    rw [h1, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hste : HasBoundedSteMismatch μ id x gHat 0 1 := by
    rw [hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, le_rfl, one_pos, fun k ↦
      ⟨hx_meas k, fun _ ↦ 0, ?_, ?_, ?_, fun _ ↦ by simp, ?_, ?_⟩⟩
    · have hm : Measurable (gHat k) := (hx_meas k).add ((hs_meas k).smul measurable_const)
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 23)
        (ae_of_all μ fun ω ↦ ?_)⟩
      calc ‖gHat k ω‖ ≤ ‖x k ω‖ + ‖s k ω • u1‖ := norm_add_le _ _
        _ ≤ 22 + 1 := add_le_add (hx_bound k ω) (by rw [norm_smul_u1, hs_abs])
        _ = 23 := by norm_num
    · have hm : Measurable (fun ω ↦ id (x k ω) + (0 : E1)) := (hx_meas k).add measurable_const
      exact ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 22)
        (ae_of_all μ fun ω ↦ by simpa using hx_bound k ω)⟩
    · have h1 : (fun ω ↦ ‖gHat k ω - (id (x k ω) + 0)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [gHat, norm_sq_smul_u1, hs_sq]
      rw [h1]
      exact integrable_const 1
    · have hm_xk :
          MeasurableSpace.comap (x k) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
        (hx_meas k).comap_le
      have hx_int : Integrable (x k) μ :=
        ⟨(hx_meas k).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 22)
          (ae_of_all μ fun ω ↦ hx_bound k ω)⟩
      have hnoise_meas : Measurable (fun ω ↦ (s k ω) • u1) := (hs_meas k).smul measurable_const
      have hnoise_int : Integrable (fun ω ↦ (s k ω) • u1) μ :=
        ⟨hnoise_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
          (ae_of_all μ fun ω ↦ by rw [norm_smul_u1, hs_abs])⟩
      have hnoise_indep : IndepFun (fun ω ↦ (s k ω) • u1) (x k) μ := by
        let gx : (Finset.range k → Bool) → E1 := fun v ↦
          (∑ j : Finset.range k,
            (1 / 5 : ℝ) * (if v j then (1 : ℝ) else -1) * (vecStep (k - j.1)).1) • u1
        have hxk_eq : x k = gx ∘ fun ω (j : Finset.range k) ↦ ω j.1 := by
          funext ω
          dsimp only [Function.comp_def, gx, x, xCoord]
          congr 1
          rw [Finset.sum_range_succ, Nat.sub_self]
          have h0 : (vecStep 0).1 = 0 := rfl
          rw [h0, mul_zero, add_zero]
          exact (Finset.sum_coe_sort (Finset.range k)
            (fun j ↦ (1 / 5 : ℝ) * (if ω j then (1 : ℝ) else -1) * (vecStep (k - j)).1)).symm
        have hnoise_eq : (fun ω ↦ (s k ω) • u1) =
            (fun v : ({k} : Finset ℕ) → Bool ↦
              (if v ⟨k, Finset.mem_singleton_self k⟩ then (1 : ℝ) else -1) • u1) ∘
              fun ω (j : ({k} : Finset ℕ)) ↦ ω j.1 := rfl
        have hind_fin : IndepFun (fun ω (j : ({k} : Finset ℕ)) ↦ ω j.1)
            (fun ω (j : Finset.range k) ↦ ω j.1) μ :=
          hindep_coord.indepFun_finset {k} (Finset.range k) (by simp)
            (fun j ↦ measurable_pi_apply j)
        rw [hxk_eq, hnoise_eq]
        exact hind_fin.comp (measurable_of_finite _) (measurable_of_finite _)
      have hnoise_sm :
          StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (s k ω) • u1) inferInstance]
            (fun ω ↦ (s k ω) • u1) :=
        (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
      have hce_noise : μ[fun ω ↦ (s k ω) • u1 | MeasurableSpace.comap (x k) inferInstance] =ᵐ[μ]
          fun _ ↦ ∫ ω, (s k ω) • u1 ∂μ :=
        MeasureTheory.condExp_indep_eq hnoise_meas.comap_le hm_xk hnoise_sm
          ((IndepFun_iff_Indep _ _ _).1 hnoise_indep)
      have hnoise_mean : ∫ ω, (s k ω) • u1 ∂μ = 0 := by
        rw [integral_smul_const, hs_mean k, zero_smul]
      have hx_sm : StronglyMeasurable[MeasurableSpace.comap (x k) inferInstance] (x k) :=
        (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
      have hce_x : μ[x k | MeasurableSpace.comap (x k) inferInstance] = x k :=
        MeasureTheory.condExp_of_stronglyMeasurable hm_xk hx_sm hx_int
      have hadd := MeasureTheory.condExp_add hx_int hnoise_int
        (MeasurableSpace.comap (x k) inferInstance)
      filter_upwards [hadd, hce_noise] with ω h1 h2
      have h3 : (μ[x k | MeasurableSpace.comap (x k) inferInstance]) ω = x k ω :=
        congrFun hce_x ω
      have hsum_eq : (μ[gHat k | MeasurableSpace.comap (x k) inferInstance]) ω =
          (μ[x k + fun ω ↦ (s k ω) • u1 | MeasurableSpace.comap (x k) inferInstance]) ω := rfl
      rw [hsum_eq, h1, Pi.add_apply, h3, h2, hnoise_mean]
      simp
    · have h1 : (fun ω ↦ ‖gHat k ω - (id (x k ω) + 0)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [gHat, norm_sq_smul_u1, hs_sq]
      rw [h1, MeasureTheory.condExp_const (hx_meas k).comap_le]
      exact Eventually.of_forall fun _ ↦ by norm_num
  refine ⟨Ω, inferInstance, μ, inferInstance, floorQ, f, id, (0 : E1 → EReal), η, 1, 1,
    4 / 5, 1, 1, 1, 1, 0, 0, 1, x, gHat, gBar, gBar,
    fun k _ ↦ fallbackWeight 1 k Nat.one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
    fun _ ↦ by norm_num, fun _ ↦ le_rfl, ⟨22, hx_bound⟩, isCompositeModel_halfNormSq_zero,
    isSubdiffKLFun_halfNormSq_zero.1, isSubdiffKLFun_halfNormSq_zero.2, hste, htraj, ?_⟩
  intro k hk C
  have herr_norm : ∀ ω, ‖gBar k ω - id (x k ω)‖ ^ 2 = (eCoord k ω) ^ 2 := fun ω ↦ by
    simp [gBar, eErr, norm_sq_smul_u1]
  have herr_int : ∫ ω, ‖gBar k ω - id (x k ω)‖ ^ 2 ∂μ =
      (1 / 25 : ℝ) * ∑ r ∈ Finset.range (k + 1), (vecStep r).2 ^ 2 := by
    simp_rw [herr_norm]
    let term : ℕ → Ω → ℝ := fun j ω ↦ ((1 / 5 : ℝ) * (vecStep (k - j)).2) * s j ω
    have he_eq : ∀ ω, (eCoord k ω) ^ 2 =
        ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1),
          (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
            (s j₁ ω * s j₂ ω) := fun ω ↦ by
      have he' : eCoord k ω = ∑ j ∈ Finset.range (k + 1), term j ω := by
        dsimp only [eCoord, term]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [he', sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [term]
      ring
    have hprod_int : ∀ j₁ j₂, Integrable (fun ω ↦
        (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
          (s j₁ ω * s j₂ ω)) μ := fun j₁ j₂ ↦ by
      have hm : Measurable (fun ω ↦
          (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
            (s j₁ ω * s j₂ ω)) :=
        measurable_const.mul ((hs_meas j₁).mul (hs_meas j₂))
      refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded
        (C := |((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)|)
        (ae_of_all μ fun ω ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul (s j₁ ω), hs_abs j₁ ω, hs_abs j₂ ω,
        mul_one, mul_one]
    calc ∫ ω, (eCoord k ω) ^ 2 ∂μ
        = ∫ ω, ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1),
            (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
              (s j₁ ω * s j₂ ω) ∂μ := by
          simp_rw [he_eq]
      _ = ∑ j₁ ∈ Finset.range (k + 1), ∫ ω, ∑ j₂ ∈ Finset.range (k + 1),
            (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
              (s j₁ ω * s j₂ ω) ∂μ := by
          refine MeasureTheory.integral_finsetSum _ fun j₁ _ ↦ ?_
          exact integrable_finsetSum _ fun j₂ _ ↦ hprod_int j₁ j₂
      _ = ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1),
            (((1 / 5 : ℝ) * (vecStep (k - j₁)).2) * ((1 / 5 : ℝ) * (vecStep (k - j₂)).2)) *
              ∫ ω, s j₁ ω * s j₂ ω ∂μ := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum _ fun j₂ _ ↦ hprod_int j₁ j₂]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          exact integral_const_mul _ _
      _ = ∑ j ∈ Finset.range (k + 1), ((1 / 5 : ℝ) * (vecStep (k - j)).2) ^ 2 := by
          refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
          rw [Finset.sum_eq_single j₁]
          · rw [hs_sq_int j₁, mul_one, sq]
          · intro j₂ _ hne
            rw [hs_cov hne.symm, mul_zero]
          · intro hmem
            exact absurd hj₁ hmem
      _ = (1 / 25 : ℝ) * ∑ j ∈ Finset.range (k + 1), (vecStep (k - j)).2 ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (1 / 25 : ℝ) * ∑ r ∈ Finset.range (k + 1), (vecStep r).2 ^ 2 := by
          congr 1
          exact Finset.sum_range_reflect (fun r ↦ (vecStep r).2 ^ 2) (k + 1)
  have hdrift_zero : ∀ ω, ∑ j ∈ bundleSet 1 k, ‖x k ω - x j ω‖ ^ 2 = 0 := fun ω ↦ by
    simp [bundleSet_one]
  have hlt : (1 - (4 / 5 : ℝ)) * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 +
      C * (1 : ℝ) ^ 2 * ∫ ω, ∑ j ∈ bundleSet 1 k, ‖x k ω - x j ω‖ ^ 2 ∂μ <
      ∫ ω, ‖gBar k ω - id (x k ω)‖ ^ 2 ∂μ := by
    simp_rw [hdrift_zero]
    rw [integral_zero, herr_int]
    have hgt := sum_vecStep_snd_sq_ge_three hk
    linarith
  refine ⟨hlt, fun h_ae ↦ ?_⟩
  have hrhs_eq : (fun ω : Ω ↦ (1 - (4 / 5 : ℝ)) * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 +
      C * (1 : ℝ) ^ 2 * ∑ j ∈ bundleSet 1 k, ‖x k ω - x j ω‖ ^ 2) = fun _ ↦ (1 / 5 : ℝ) := by
    ext ω
    rw [hdrift_zero ω]
    norm_num
  rw [hrhs_eq] at h_ae
  have hint_le := MeasureTheory.integral_mono_ae integrable_condExp (integrable_const _) h_ae
  rw [MeasureTheory.integral_condExp (hx_meas k).comap_le, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hint_le
  rw [herr_int] at hint_le
  have hgt := sum_vecStep_snd_sq_ge_three hk
  linarith

end Lemma2SteDisproof

/-! ### Lemma 2 counterexample under the literal Section 3.1 (`HasBoundedEmaMismatch`) reading -/

section Lemma2EmaDisproof

/-- **Refutation of Lemma 2 (`ARXIVqmino.tex:240-246`, literal Section 3.1 `HasBoundedEmaMismatch`
reading)**: taking `H = EuclideanSpace ℝ (Fin 1)`, `f(x) = ‖x‖²/2`, `r = ι_{0}` (`x_k = 0`),
`m = 1`, `T_FW = 1`, `ρ = 1`, `β = 1/2`, `η_k = 1/2`, and zero-mean symmetric EMA gradients
`ḡ_k = ±e₁` (`δ = 0`, `σ = 1`), both unconditional and conditional tracking errors equal `1`,
strictly exceeding `(1 - β) σ² + 2 δ² + C L² · 0 = 1/2` for all `k : ℕ` and all `C : ℝ`. -/
theorem lemma2_ema_reading_disproof :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (r : EuclideanSpace ℝ (Fin 1) → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
      (β lam ρ epsZ L ΦStar δ σ : ℝ)
      (x gHat gBar d : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (α : (k : ℕ) → Ω → Fin (bundleLen m k) → ℝ),
      0 < m ∧ 0 < T_FW ∧ 0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ k, η k ≤ ρ / (2 * L)) ∧ (∀ k, η (k + 1) ≤ η k) ∧
      (∃ D : ℝ, ∀ k ω, ‖x k ω‖ ≤ D) ∧
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedEmaMismatch μ gradf x gBar δ σ ∧
      (∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω)) ∧
      (∀ k : ℕ, ∀ C : ℝ,
        (1 - β) * σ ^ 2 + 2 * δ ^ 2 +
          C * L ^ 2 * ∫ ω, ∑ j ∈ bundleSet m k, ‖x k ω - x j ω‖ ^ 2 ∂μ <
            ∫ ω, ‖gBar k ω - gradf (x k ω)‖ ^ 2 ∂μ ∧
        ¬ (μ[fun ω ↦ ‖gBar k ω - gradf (x k ω)‖ ^ 2 |
              MeasurableSpace.comap (x k) inferInstance] ≤ᵐ[μ]
            fun ω ↦ (1 - β) * σ ^ 2 + 2 * δ ^ 2 +
              C * L ^ 2 * ∑ j ∈ bundleSet m k, ‖x k ω - x j ω‖ ^ 2)) := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProb
  let r : E1 → EReal := fun v ↦ if v ∈ ({0} : Set E1) then ((0 : ℝ) : EReal) else ⊤
  let f : E1 → ℝ := fun v ↦ ‖v‖ ^ 2 / 2
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let u : Bool → E1 := fun b ↦ if b then u1 else -u1
  let x : ℕ → Bool → E1 := fun _ _ ↦ 0
  let gHat : ℕ → Bool → E1 := fun k b ↦ match k with
    | 0 => (2 : ℝ) • u b
    | _ + 1 => u b
  let gBar : ℕ → Bool → E1 := fun _ b ↦ u b
  have hr_prop : TauCeti.IsProper r := TauCeti.isProper_ite (Set.singleton_nonempty 0) (fun _ ↦ 0)
  have hr_lsc : LowerSemicontinuous r := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    by_cases ha : a < 0
    · have hpre : r ⁻¹' Set.Ioi a = Set.univ := by
        ext v
        by_cases hv : v = 0
        · simp [r, hv, ha]
        · simp [r, hv, lt_top_iff_ne_top.2 ha.ne_top]
      rw [hpre]; exact isOpen_univ
    · have ha0 : 0 ≤ a := le_of_not_gt ha
      by_cases htop : a < ⊤
      · have hpre : r ⁻¹' Set.Ioi a = ({0} : Set E1)ᶜ := by
          ext v
          by_cases hv : v = 0
          · simp [r, hv, not_lt.2 ha0]
          · simp [r, hv, htop]
        rw [hpre]; exact isClosed_singleton.isOpen_compl
      · have ha_top : a = ⊤ := top_le_iff.1 (le_of_not_gt htop)
        have hpre : r ⁻¹' Set.Ioi a = ∅ := by
          ext v; simp [ha_top]
        rw [hpre]; exact isOpen_empty
  have hr_conv : Convex ℝ {p : E1 × ℝ | r p.1 ≤ (p.2 : EReal)} := by
    have hepi : {p : E1 × ℝ | r p.1 ≤ (p.2 : EReal)} = ({0} : Set E1) ×ˢ Set.Ici (0 : ℝ) := by
      ext p
      by_cases hp : p.1 = 0
      · simp [r, hp]
      · simp [r, hp]
    rw [hepi]
    exact (convex_singleton (0 : E1)).prod (convex_Ici 0)
  have hcomp : IsCompositeModel f id r 1 0 := by
    rw [isCompositeModel_iff]
    refine ⟨one_pos, TauCeti.hasLipschitzGrad_half_norm_sq, hr_prop, hr_lsc, hr_conv, fun v ↦ ?_⟩
    rw [TauCeti.erealCompositeObj_def]
    by_cases hv : v = 0
    · simp [f, r, hv]
    · simp [r, hv]
  have hPhi_eq : ∀ v, TauCeti.erealCompositeObj f r v = r v := fun v ↦ by
    rw [TauCeti.erealCompositeObj_def]
    by_cases hv : v = 0
    · simp [f, r, hv]
    · simp [r, hv]
  have hKL_0 : HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 := by
    rw [hasKLPropertyAt_iff, VariationalAnalysis.hasLocalSubdiffKLAt_iff]
    refine ⟨by rw [hPhi_eq 0]; simp [r], by rw [hPhi_eq 0]; simp [r],
      Set.univ, Filter.univ_mem, 1, TauCeti.lojasiewiczProfile 1 (1 / 2), ?_⟩
    refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
        ⟨by norm_num, by norm_num⟩,
      fun y _ _ hyt hy_mem ↦ ?_⟩
    exfalso
    have hPhi0 : TauCeti.erealCompositeObj f r 0 = 0 := by rw [hPhi_eq 0]; simp [r]
    rw [hPhi_eq y, hPhi0] at hy_mem
    rw [hPhi_eq y] at hyt
    by_cases hy : y = 0
    · simp only [r, hy, Set.mem_singleton_iff, ↓reduceIte, EReal.toReal_coe, EReal.toReal_zero,
        zero_add, mem_Ioo] at hy_mem
      linarith [hy_mem.1]
    · simp only [r, Set.mem_singleton_iff, hy, ↓reduceIte, ne_eq, not_true_eq_false] at hyt
  have hKL_fun : VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) := by
    rw [VariationalAnalysis.isSubdiffKLFun_iff]
    intro xStar hxne
    by_cases hx : xStar = 0
    · subst hx; exact hasKLPropertyAt_iff.1 hKL_0
    · exfalso
      have hemp : VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f r) xStar = ∅ :=
        VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top (by rw [hPhi_eq xStar]; simp [r, hx])
      rw [hemp] at hxne
      exact hxne.ne_empty rfl
  have hprox_zero : ∀ τ : ℝ≥0, ∀ v : E1, 0 < τ → TauCeti.proximalMap r τ v = 0 := by
    intro τ v hτ
    have hnt : r (TauCeti.proximalMap r τ v) ≠ ⊤ :=
      TauCeti.apply_proximalMap_ne_top hr_prop hr_conv hr_lsc hτ v
    by_contra hne
    have htop : r (TauCeti.proximalMap r τ v) = ⊤ :=
      ite_eq_right (fun hmem ↦ hne (Set.mem_singleton_iff.1 hmem))
    exact hnt htop
  have hgBar_ema : ∀ k b, gBar k b = emaGrad (1 / 2) (fun i ↦ gHat i b) k := by
    intro k b
    induction k with
    | zero =>
      rw [emaGrad_zero]
      dsimp only [gBar, gHat]
      module
    | succ k ih =>
      rw [emaGrad_succ, ← ih]
      dsimp only [gBar, gHat]
      module
  have htraj : ∀ b, IsQMinoTrajectory floorQ r η 1 1 (1 / 2) 1 1 1
      (fun k ↦ x k b) (fun k ↦ gHat k b) (fun k ↦ gBar k b) (fun k ↦ gBar k b)
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := fun b ↦ by
    refine isQMinoTrajectory_one_bundle floorQ r η (1 / 2) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
      (fun _ ↦ by norm_num) (fun k ↦ x k b) (fun k ↦ gHat k b) (fun k ↦ gBar k b)
      (fun k ↦ gBar k b) (fun k ↦ hgBar_ema k b) (fun _ ↦ rfl) fun k ↦ ?_
    exact (hprox_zero (Real.toNNReal (η k)) _ (by norm_num [η])).symm
  have hu_sq : ∀ b, ‖u b‖ ^ 2 = 1 := fun b ↦ by
    cases b <;> simp [u, norm_u1]
  have hema : HasBoundedEmaMismatch fairCoin id x gBar 0 1 := by
    rw [hasBoundedEmaMismatch_iff, hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, le_rfl, one_pos, fun k ↦
      ⟨measurable_const, fun _ ↦ 0, ?_, ?_, ?_, fun _ ↦ by simp, ?_, ?_⟩⟩
    · exact integrable_bernoulliMeasure true false _ u
    · exact integrable_bernoulliMeasure true false _ _
    · exact integrable_bernoulliMeasure true false _ _
    · have hcomap : MeasurableSpace.comap (x k) inferInstance = ⊥ :=
        MeasurableSpace.comap_const (0 : E1)
      rw [hcomap, MeasureTheory.condExp_bot]
      refine Eventually.of_forall fun b ↦ ?_
      have hint : ∫ z, u z ∂fairCoin = 0 := by
        have h := ProbabilityTheory.integral_bernoulliMeasure true false
          ⟨1 / 2, by norm_num, by norm_num⟩ u
        change ∫ z, u z ∂fairCoin = _ at h
        rw [h]
        change (1 / 2 : ℝ) • u true + (1 - (1 / 2 : ℝ)) • u false = 0
        dsimp only [u]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        module
      simpa [gBar, x] using hint
    · have h1 : (fun b ↦ ‖gBar k b - (id (x k b) + 0)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b; simp [gBar, x, hu_sq b]
      rw [h1, show MeasurableSpace.comap (x k) inferInstance = ⊥ from
        MeasurableSpace.comap_const (0 : E1), MeasureTheory.condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
      norm_num
  refine ⟨Bool, inferInstance, fairCoin, inferInstance, floorQ, f, id, r, η, 1, 1,
    1 / 2, 1, 1, 1, 1, 0, 0, 1, x, gHat, gBar, gBar,
    fun k _ ↦ fallbackWeight 1 k Nat.one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
    fun _ ↦ by norm_num, fun _ ↦ le_rfl, ⟨0, fun _ _ ↦ by simp [x]⟩,
    hcomp, hKL_fun, hKL_0, hema, htraj, ?_⟩
  intro k C
  have herr1 : (fun b ↦ ‖gBar k b - id (x k b)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b; simp [gBar, x, hu_sq b]
  have hdrift0 : ∀ b, ∑ j ∈ bundleSet 1 k, ‖x k b - x j b‖ ^ 2 = 0 := fun b ↦ by
    simp [bundleSet_one]
  refine ⟨?_, fun h_ae ↦ ?_⟩
  · have h1_int : ∫ _ : Bool, (1 : ℝ) ∂fairCoin = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
    simp_rw [herr1, hdrift0]
    rw [h1_int, integral_zero]
    norm_num
  · have hce1 : fairCoin[fun b ↦ ‖gBar k b - id (x k b)‖ ^ 2 |
        MeasurableSpace.comap (x k) inferInstance] = fun _ ↦ (1 : ℝ) := by
      rw [herr1, show MeasurableSpace.comap (x k) inferInstance = ⊥ from
        MeasurableSpace.comap_const (0 : E1), MeasureTheory.condExp_bot]
      ext _
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hrhs_eq : (fun b ↦ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 2 +
        C * (1 : ℝ) ^ 2 * ∑ j ∈ bundleSet 1 k, ‖x k b - x j b‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) := by
      ext b; rw [hdrift0 b]; norm_num
    rw [hce1, hrhs_eq] at h_ae
    have hpt : (1 : ℝ) ≤ 1 / 2 := by
      have hae' : ∀ᵐ b ∂fairCoin, (1 : ℝ) ≤ 1 / 2 := h_ae
      rw [MeasureTheory.ae_iff] at hae'
      by_contra _
      have hall : {b : Bool | ¬ (1 : ℝ) ≤ 1 / 2} = Set.univ := by
        ext b; norm_num
      rw [hall, measure_univ] at hae'
      exact one_ne_zero hae'
    norm_num at hpt

end Lemma2EmaDisproof

end

end Papers.arxiv_2610_00738
