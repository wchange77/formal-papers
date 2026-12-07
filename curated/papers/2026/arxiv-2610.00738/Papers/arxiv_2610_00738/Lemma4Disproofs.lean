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

public import Papers.arxiv_2610_00738.Lemma2Disproofs

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Refutation of Lemma 4 (Sufficient Decrease / Descent Lemma)

Proves under standard Lean axioms alone that Lemma 4 (`ARXIVqmino.tex:252-257`, Appendix A proof
`ARXIVqmino.tex:427-523`) is false at iteration `k = 1` under **both** readings of the Section 3.1
stochastic assumptions, even when all Section 2, Section 3.1, KL, stepsize
(`η_k = 1 / (2 (k + 1))` satisfying `0 < η_k ≤ ρ / (2L)`, monotonicity, `∑ η_k = ∞`,
`∑ η_k² < ∞`), and uniform iterate boundedness (`∃ D, ∀ k ω, ‖x_k(ω)‖ ≤ D`) conditions hold:

* `Papers.arxiv_2610_00738.lemma4_ste_reading_disproof`: Appendix A (`HasBoundedSteMismatch`)
  reading on `Bool` with `p = 1 / 362`, `β = 9 / 10`, `δ = 0`, `σ = 1`. At `ω = true`
  (`μ {true} = 1 / 362 > 0`), `x_1` is injective so conditioning on `x_1` is pointwise `id`,
  giving `Φ(x_2(true)) = 81 / 800 > -71 / 400 = RHS` for every `C : ℝ`.
* `Papers.arxiv_2610_00738.lemma4_ema_reading_disproof`: literal Section 3.1
  (`HasBoundedEmaMismatch`) reading on `Bool` with fair coin, `β = 9 / 10`, `δ = 0`, `σ = 1`,
  failing both `μ`-a.e. (`¬ (LHS ≤ᵐ[μ] RHS)`) and in unconditional expectation (`1 / 32 > -3 / 80`)
  at `k = 1` for every `C : ℝ`.

## Source correspondence

* `ARXIVqmino.tex:252-257` (Lemma 4) and `ARXIVqmino.tex:427-523` (Appendix A proof):
  `lemma4_ste_reading_disproof`, `lemma4_ema_reading_disproof`.
-/

public section

namespace Papers.arxiv_2610_00738

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators NNReal

section SharedLocalHelpers

private abbrev E1L4 : Type := EuclideanSpace ℝ (Fin 1)

private def u1L4 : E1L4 := WithLp.toLp 2 ![1]

private def floorQL4 {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (Int.floor (v i) : ℝ)

private lemma norm_u1L4 : ‖u1L4‖ = 1 := by
  have hsq : ‖u1L4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u1L4]
  nlinarith [norm_nonneg u1L4]

private lemma norm_smul_u1L4 (c : ℝ) : ‖c • u1L4‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_u1L4, mul_one]

private lemma norm_sq_smul_u1L4 (c : ℝ) : ‖c • u1L4‖ ^ 2 = c ^ 2 := by
  rw [norm_smul_u1L4, sq_abs]

private def etaHarmonic (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))

private lemma etaHarmonic_pos (k : ℕ) : 0 < etaHarmonic k := by
  dsimp only [etaHarmonic]
  positivity

private lemma etaHarmonic_le_half (k : ℕ) : etaHarmonic k ≤ 1 / 2 := by
  dsimp only [etaHarmonic]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma etaHarmonic_antitone (k : ℕ) : etaHarmonic (k + 1) ≤ etaHarmonic k := by
  dsimp only [etaHarmonic]
  have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  refine div_le_div_of_nonneg_left zero_le_one hk ?_
  push_cast
  linarith

private lemma etaHarmonic_not_summable : ¬ Summable etaHarmonic := by
  intro hs
  have hs2 : Summable (fun k : ℕ ↦ (2 : ℝ) * etaHarmonic k) := hs.mul_left 2
  have heq : (fun k : ℕ ↦ (2 : ℝ) * etaHarmonic k) =
      fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) := by
    ext k
    dsimp only [etaHarmonic]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq] at hs2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hs2)

private lemma etaHarmonic_sq_summable : Summable (fun k : ℕ ↦ etaHarmonic k ^ 2) := by
  have hp : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
    simp
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hp
  have hscaled := hshift.mul_left (1 / 4 : ℝ)
  have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      fun k : ℕ ↦ etaHarmonic k ^ 2 := by
    ext k
    dsimp only [etaHarmonic]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rwa [heq] at hscaled

end SharedLocalHelpers

/-! ### Lemma 4 counterexample under the Appendix A (`HasBoundedSteMismatch`) reading -/

section Lemma4SteDisproof

private noncomputable def skewedCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 362, by norm_num, by norm_num⟩

private lemma skewedCoin_isProb : IsProbabilityMeasure skewedCoin := by
  dsimp only [skewedCoin]
  infer_instance

private lemma skewedCoin_singleton_true_ne_zero : skewedCoin {true} ≠ 0 := by
  intro h0
  have hmem : (true : Bool) ∈ ({true} : Set Bool) := Set.mem_singleton true
  have hnmem : (false : Bool) ∉ ({true} : Set Bool) := by decide
  have hreal := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    (x := true) (y := false) ⟨1 / 362, by norm_num, by norm_num⟩
    (MeasurableSet.singleton true) hmem hnmem
  change skewedCoin.real {true} = (1 / 362 : ℝ) at hreal
  rw [MeasureTheory.measureReal_def, h0] at hreal
  norm_num at hreal

private def steXi : ℕ → Bool → ℝ
  | 0, true => 19
  | 0, false => -19 / 361
  | _ + 1, _ => 0

private def steState : ℕ → Bool → ℝ × ℝ
  | 0, _ => (1, 0)
  | k + 1, ω =>
    let cur := steState k ω
    let gBarCur := 9 / 10 * cur.2 + 1 / 10 * (cur.1 + steXi k ω)
    (cur.1 - etaHarmonic k * gBarCur, gBarCur)

private lemma steState_zero (ω : Bool) : steState 0 ω = (1, 0) := rfl

private lemma steState_succ (k : ℕ) (ω : Bool) :
    steState (k + 1) ω =
      ( (steState k ω).1 -
          etaHarmonic k * (9 / 10 * (steState k ω).2 + 1 / 10 * ((steState k ω).1 + steXi k ω)),
        9 / 10 * (steState k ω).2 + 1 / 10 * ((steState k ω).1 + steXi k ω) ) := rfl

private lemma steState_bound (k : ℕ) (ω : Bool) :
    |(steState k ω).1| ≤ 20 * (2 : ℝ) ^ k ∧ |(steState k ω).2| ≤ 20 * (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    rw [steState_zero]
    norm_num
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hxi : |steXi k ω| ≤ 20 * (2 : ℝ) ^ k := by
      cases k with
      | zero =>
        cases ω <;> dsimp only [steXi] <;> norm_num
      | succ k' =>
        have h0 : steXi (k' + 1) ω = 0 := rfl
        rw [h0, abs_zero]
        positivity
    rw [steState_succ]
    set u := (steState k ω).1
    set v := (steState k ω).2
    set g := 9 / 10 * v + 1 / 10 * (u + steXi k ω)
    have hg : |g| ≤ 11 / 10 * (20 * (2 : ℝ) ^ k) := by
      dsimp only [g]
      calc |9 / 10 * v + 1 / 10 * (u + steXi k ω)|
          ≤ |9 / 10 * v| + |1 / 10 * (u + steXi k ω)| := abs_add_le _ _
        _ = 9 / 10 * |v| + 1 / 10 * |u + steXi k ω| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        _ ≤ 9 / 10 * |v| + 1 / 10 * (|u| + |steXi k ω|) := by
            gcongr; exact abs_add_le _ _
        _ ≤ 9 / 10 * (20 * (2 : ℝ) ^ k) + 1 / 10 * (20 * (2 : ℝ) ^ k + 20 * (2 : ℝ) ^ k) := by
            gcongr
        _ = 11 / 10 * (20 * (2 : ℝ) ^ k) := by ring
    have hu : |u - etaHarmonic k * g| ≤ 20 * (2 : ℝ) ^ (k + 1) := by
      have hη0 := etaHarmonic_pos k
      have hηh := etaHarmonic_le_half k
      calc |u - etaHarmonic k * g|
          ≤ |u| + |etaHarmonic k * g| := abs_sub _ _
        _ = |u| + etaHarmonic k * |g| := by rw [abs_mul, abs_of_pos hη0]
        _ ≤ 20 * (2 : ℝ) ^ k + 1 / 2 * (11 / 10 * (20 * (2 : ℝ) ^ k)) := by
            gcongr
        _ = 31 / 20 * (20 * (2 : ℝ) ^ k) := by ring
        _ ≤ 2 * (20 * (2 : ℝ) ^ k) := by
            have hp : 0 ≤ (20 * (2 : ℝ) ^ k) := by positivity
            linarith
        _ = 20 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hv : |g| ≤ 20 * (2 : ℝ) ^ (k + 1) := by
      refine hg.trans ?_
      have hp : 0 ≤ (20 * (2 : ℝ) ^ k) := by positivity
      calc 11 / 10 * (20 * (2 : ℝ) ^ k) ≤ 2 * (20 * (2 : ℝ) ^ k) := by linarith
        _ = 20 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    exact ⟨hu, hv⟩

private lemma steLyap_step {t u e : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 200) :
    ((1 - t) * u - 9 / 10 * t * e) ^ 2 + (9 / 10 * (1 + t) * e + t * u) ^ 2 ≤
      u ^ 2 + e ^ 2 := by
  have h3 : 0 ≤ (19 / 100 - 81 / 50 * t - 171 / 50 * t ^ 2) * e ^ 2 := by
    have hcoeff : 0 ≤ 19 / 100 - 81 / 50 * t - 171 / 50 * t ^ 2 := by nlinarith
    exact mul_nonneg hcoeff (sq_nonneg e)
  have h4 : 0 ≤ (2 * t - 2 * t ^ 2 - 9 / 5 * t ^ 2) * u ^ 2 := by
    have hcoeff : 0 ≤ 2 * t - 2 * t ^ 2 - 9 / 5 * t ^ 2 := by nlinarith
    exact mul_nonneg hcoeff (sq_nonneg u)
  have hid : u ^ 2 + e ^ 2 -
      (((1 - t) * u - 9 / 10 * t * e) ^ 2 + (9 / 10 * (1 + t) * e + t * u) ^ 2) =
      (2 * t - 2 * t ^ 2 - 9 / 5 * t ^ 2) * u ^ 2 +
        (19 / 100 - 81 / 50 * t - 171 / 50 * t ^ 2) * e ^ 2 +
        (9 / 5 * t ^ 2 * (u ^ 2 + e ^ 2) - 18 / 5 * t ^ 2 * (u * e)) := by
    ring
  have hcross : 0 ≤ 9 / 5 * t ^ 2 * (u ^ 2 + e ^ 2) - 18 / 5 * t ^ 2 * (u * e) := by
    have hsq : 9 / 5 * t ^ 2 * (u ^ 2 + e ^ 2) - 18 / 5 * t ^ 2 * (u * e) =
        9 / 5 * t ^ 2 * (u - e) ^ 2 := by ring
    rw [hsq]
    positivity
  linarith

/-- **Refutation of Lemma 4 (`ARXIVqmino.tex:252-257`, Appendix A `HasBoundedSteMismatch`
reading)**: on `H = EuclideanSpace ℝ (Fin 1)` with `f(x) = ‖x‖²/2` (`L = 1`, `r = 0`,
global KL), `m = 1`, `T_FW = 1`, `ρ = 1`, `β = 9/10`, `η_k = 1 / (2 (k + 1))`, uniformly
bounded iterates, and zero-bias unit-variance STE noise (`δ = 0, σ = 1`) supported on `k = 0`,
the conditional descent inequality fails at `k = 1` on the positive-probability event `{true}`
(`Φ(x_2(true)) = 81 / 800 > -71 / 400`) for every `C : ℝ`. -/
theorem lemma4_ste_reading_disproof :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (r : EuclideanSpace ℝ (Fin 1) → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
      (β lam ρ epsZ L ΦStar δ σ : ℝ)
      (x gHat gBar d : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (α : (k : ℕ) → Ω → Fin (bundleLen m k) → ℝ),
      0 < m ∧ 0 < T_FW ∧ 0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ k, 0 < η k ∧ η k ≤ ρ / (2 * L)) ∧ (∀ k, η (k + 1) ≤ η k) ∧
      (¬ Summable η) ∧ Summable (fun k ↦ η k ^ 2) ∧
      (∃ D : ℝ, ∀ k ω, ‖x k ω‖ ≤ D) ∧
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedSteMismatch μ gradf x gHat δ σ ∧
      (∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω)) ∧
      (∀ C : ℝ,
        ¬ (μ[fun ω ↦ (TauCeti.erealCompositeObj f r (x 2 ω)).toReal |
              MeasurableSpace.comap (x 1) inferInstance] ≤ᵐ[μ]
            fun ω ↦ (TauCeti.erealCompositeObj f r (x 1 ω)).toReal -
              (η 1 / 4) * (μ[fun ω' ↦ ‖(1 / η 1) • (x 1 ω' - x 2 ω')‖ ^ 2 |
                MeasurableSpace.comap (x 1) inferInstance] ω) +
              η 1 * ‖gBar 1 ω - d 1 ω‖ ^ 2 +
              η 1 * (1 - β) * σ ^ 2 + 2 * η 1 * δ ^ 2 +
              C * (η 1 * L ^ 2 * ∑ j ∈ bundleSet m 1, ‖x 1 ω - x j ω‖ ^ 2))) := by
  have : IsProbabilityMeasure skewedCoin := skewedCoin_isProb
  let xCoord : ℕ → Bool → ℝ := fun k ω ↦ (steState k ω).1
  let gHatCoord : ℕ → Bool → ℝ := fun k ω ↦ xCoord k ω + steXi k ω
  let gBarCoord : ℕ → Bool → ℝ := fun k ω ↦ 9 / 10 * (steState k ω).2 + 1 / 10 * gHatCoord k ω
  let x : ℕ → Bool → E1L4 := fun k ω ↦ xCoord k ω • u1L4
  let gHat : ℕ → Bool → E1L4 := fun k ω ↦ gHatCoord k ω • u1L4
  let gBar : ℕ → Bool → E1L4 := fun k ω ↦ gBarCoord k ω • u1L4
  let f : E1L4 → ℝ := fun v ↦ ‖v‖ ^ 2 / 2
  have hstate_snd : ∀ k ω, (steState (k + 1) ω).2 = gBarCoord k ω := fun _ _ ↦ rfl
  have hx_step : ∀ k ω, x (k + 1) ω = x k ω - etaHarmonic k • gBar k ω := fun k ω ↦ by
    have h1 : xCoord (k + 1) ω = xCoord k ω - etaHarmonic k * gBarCoord k ω := rfl
    dsimp only [x, gBar]
    rw [h1]
    module
  have hgBar_ema : ∀ k ω, gBar k ω = emaGrad (9 / 10) (fun i ↦ gHat i ω) k := by
    intro k ω
    induction k with
    | zero =>
      rw [emaGrad_zero]
      have h0 : (steState 0 ω).2 = 0 := rfl
      dsimp only [gBar, gHat, gBarCoord]
      rw [h0]
      module
    | succ k ih =>
      rw [emaGrad_succ, ← ih]
      dsimp only [gBar, gHat, gBarCoord]
      rw [hstate_snd k ω]
      module
  have htraj : ∀ ω, IsQMinoTrajectory floorQL4 (0 : E1L4 → EReal) etaHarmonic 1 1 (9 / 10)
      1 1 1 (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ gBar k ω)
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := fun ω ↦ by
    refine isQMinoTrajectory_one_bundle floorQL4 0 etaHarmonic (9 / 10) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
      etaHarmonic_pos (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω)
      (fun k ↦ gBar k ω) (fun k ↦ hgBar_ema k ω) (fun _ ↦ rfl) fun k ↦ ?_
    rw [proximalMap_zero_eq]
    exact hx_step k ω
  have hx_bound : ∃ D : ℝ, ∀ k ω, ‖x k ω‖ ≤ D := by
    let B : ℝ := 20 * (2 : ℝ) ^ 100
    have hB_nn : 0 ≤ B := by positivity
    have hlyap_ge : ∀ m : ℕ, ∀ ω,
        ((steState (100 + m) ω).1) ^ 2 +
          ((steState (100 + m) ω).2 - (steState (100 + m) ω).1) ^ 2 ≤
        ((steState 100 ω).1) ^ 2 + ((steState 100 ω).2 - (steState 100 ω).1) ^ 2 := by
      intro m ω
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep_pos : 100 + (m + 1) = (100 + m) + 1 := by omega
        rw [hstep_pos]
        let u := (steState (100 + m) ω).1
        let vPrev := (steState (100 + m) ω).2
        let e := vPrev - u
        let t := etaHarmonic (100 + m)
        have ht0 : 0 ≤ t := (etaHarmonic_pos _).le
        have ht : t ≤ 1 / 200 := by
          dsimp only [t, etaHarmonic]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hm : (100 : ℝ) ≤ ((100 + m : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 100 ≤ 100 + m)
          linarith
        have hξ0 : steXi (100 + m) ω = 0 := by
          have hk : 100 + m = (99 + m) + 1 := by omega
          rw [hk]
          rfl
        have h1 : (steState ((100 + m) + 1) ω).1 = (1 - t) * u - 9 / 10 * t * e := by
          rw [steState_succ, hξ0]
          change u - t * (9 / 10 * vPrev + 1 / 10 * (u + 0)) = _
          dsimp only [e]
          ring
        have h2 : (steState ((100 + m) + 1) ω).2 - (steState ((100 + m) + 1) ω).1 =
            9 / 10 * (1 + t) * e + t * u := by
          rw [steState_succ, hξ0]
          change (9 / 10 * vPrev + 1 / 10 * (u + 0)) -
            (u - t * (9 / 10 * vPrev + 1 / 10 * (u + 0))) = _
          dsimp only [e]
          ring
        calc ((steState ((100 + m) + 1) ω).1) ^ 2 +
              ((steState ((100 + m) + 1) ω).2 - (steState ((100 + m) + 1) ω).1) ^ 2
            = ((1 - t) * u - 9 / 10 * t * e) ^ 2 + (9 / 10 * (1 + t) * e + t * u) ^ 2 := by
              rw [h2, h1]
          _ ≤ u ^ 2 + e ^ 2 := steLyap_step ht0 ht
          _ ≤ _ := ih
    refine ⟨3 * B, fun k ω ↦ ?_⟩
    dsimp only [x, xCoord]
    rw [norm_smul_u1L4]
    by_cases hk : k ≤ 100
    · have hb := (steState_bound k ω).1
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 100 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      have h20 : 20 * (2 : ℝ) ^ k ≤ B := by
        dsimp only [B]
        linarith
      linarith [hb, h20]
    · have hk100 : 100 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk100
      have hsq1 : ((steState (100 + m) ω).1) ^ 2 ≤
          ((steState 100 ω).1) ^ 2 + ((steState 100 ω).2 - (steState 100 ω).1) ^ 2 :=
        le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hlyap_ge m ω)
      have hb1 := (steState_bound 100 ω).1
      have hb2 := (steState_bound 100 ω).2
      have hsub : |(steState 100 ω).2 - (steState 100 ω).1| ≤ 2 * B :=
        (abs_sub _ _).trans (by dsimp only [B]; linarith)
      have h1 : ((steState 100 ω).1) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have h2 : ((steState 100 ω).2 - (steState 100 ω).1) ^ 2 ≤ (2 * B) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      have hsq3 : |(steState (100 + m) ω).1| ^ 2 ≤ (3 * B) ^ 2 := by
        rw [sq_abs]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq3 (by linarith)).2
  have hste : HasBoundedSteMismatch skewedCoin id x gHat 0 1 := by
    rw [hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, le_rfl, one_pos, fun k ↦
      ⟨measurable_of_finite _, fun _ ↦ 0, ?_, ?_, ?_, fun _ ↦ by simp, ?_, ?_⟩⟩
    · exact integrable_bernoulliMeasure true false _ (gHat k)
    · exact integrable_bernoulliMeasure true false _ (fun ω ↦ id (x k ω) + 0)
    · exact integrable_bernoulliMeasure true false _ _
    · cases k with
      | zero =>
        have hx0_c : x 0 = fun _ ↦ u1L4 := by
          ext ω i; simp [x, xCoord, steState_zero]
        have hcomap : MeasurableSpace.comap (x 0) inferInstance = ⊥ := by
          rw [hx0_c]; exact MeasurableSpace.comap_const u1L4
        rw [hcomap, MeasureTheory.condExp_bot]
        have hint : ∫ ω, gHat 0 ω ∂skewedCoin = u1L4 := by
          have hg0 : gHat 0 = fun ω ↦ u1L4 + steXi 0 ω • u1L4 := by
            funext ω
            have hx0_val : xCoord 0 ω = 1 := rfl
            dsimp only [gHat, gHatCoord]
            rw [hx0_val]
            module
          have h1_int : Integrable (fun _ : Bool ↦ u1L4) skewedCoin := integrable_const _
          have h2_int : Integrable (fun ω : Bool ↦ steXi 0 ω • u1L4) skewedCoin :=
            integrable_bernoulliMeasure true false _ _
          rw [hg0]
          dsimp only
          rw [integral_add h1_int h2_int,
            integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
            integral_smul_const]
          have hξ_mean : ∫ ω, steXi 0 ω ∂skewedCoin = 0 := by
            have h := ProbabilityTheory.integral_bernoulliMeasure true false
              ⟨1 / 362, by norm_num, by norm_num⟩ (steXi 0)
            change ∫ ω, steXi 0 ω ∂skewedCoin = _ at h
            rw [h]
            change (1 / 362 : ℝ) • steXi 0 true + (1 - (1 / 362 : ℝ)) • steXi 0 false = 0
            dsimp only [steXi]
            norm_num
          rw [hξ_mean, zero_smul, add_zero]
        refine Eventually.of_forall fun ω ↦ ?_
        rw [hint]
        simp [hx0_c]
      | succ k' =>
        have hgh : gHat (k' + 1) = x (k' + 1) := by
          funext ω
          have hξ0 : steXi (k' + 1) ω = 0 := rfl
          dsimp only [gHat, gHatCoord, x]
          rw [hξ0, add_zero]
        have hx_sm : StronglyMeasurable[MeasurableSpace.comap (x (k' + 1)) inferInstance]
            (x (k' + 1)) := (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
        have hx_int : Integrable (x (k' + 1)) skewedCoin :=
          integrable_bernoulliMeasure true false _ _
        have hce : skewedCoin[x (k' + 1) | MeasurableSpace.comap (x (k' + 1)) inferInstance] =
            x (k' + 1) :=
          MeasureTheory.condExp_of_stronglyMeasurable (measurable_of_finite _).comap_le hx_sm hx_int
        rw [hgh, hce]
        exact Eventually.of_forall fun ω ↦ by simp
    · cases k with
      | zero =>
        have hx0_c : x 0 = fun _ ↦ u1L4 := by
          ext ω i; simp [x, xCoord, steState_zero]
        have hcomap : MeasurableSpace.comap (x 0) inferInstance = ⊥ := by
          rw [hx0_c]; exact MeasurableSpace.comap_const u1L4
        rw [hcomap, MeasureTheory.condExp_bot]
        have hsq : (fun ω ↦ ‖gHat 0 ω - (id (x 0 ω) + 0)‖ ^ 2) = fun ω ↦ (steXi 0 ω) ^ 2 := by
          ext ω
          have hd : gHat 0 ω - (id (x 0 ω) + 0) = steXi 0 ω • u1L4 := by
            dsimp only [gHat, gHatCoord, x, id]
            module
          rw [hd, norm_sq_smul_u1L4]
        rw [hsq]
        have hint : ∫ ω, (steXi 0 ω) ^ 2 ∂skewedCoin = 1 := by
          have h := ProbabilityTheory.integral_bernoulliMeasure true false
            ⟨1 / 362, by norm_num, by norm_num⟩ (fun ω ↦ (steXi 0 ω) ^ 2)
          change ∫ ω, (steXi 0 ω) ^ 2 ∂skewedCoin = _ at h
          rw [h]
          change (1 / 362 : ℝ) • (steXi 0 true) ^ 2 +
            (1 - (1 / 362 : ℝ)) • (steXi 0 false) ^ 2 = 1
          dsimp only [steXi]
          norm_num
        rw [hint]
        exact Eventually.of_forall fun _ ↦ by norm_num
      | succ k' =>
        have h0 : (fun ω ↦ ‖gHat (k' + 1) ω - (id (x (k' + 1) ω) + 0)‖ ^ 2) =
            fun _ ↦ (0 : ℝ) := by
          ext ω
          have hξ0 : steXi (k' + 1) ω = 0 := rfl
          simp [gHat, gHatCoord, x, hξ0]
        rw [h0, MeasureTheory.condExp_const (measurable_of_finite _).comap_le]
        exact Eventually.of_forall fun _ ↦ by norm_num
  refine ⟨Bool, inferInstance, skewedCoin, inferInstance, floorQL4, f, id, (0 : E1L4 → EReal),
    etaHarmonic, 1, 1, 9 / 10, 1, 1, 1, 1, 0, 0, 1, x, gHat, gBar, gBar,
    fun k _ ↦ fallbackWeight 1 k Nat.one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
    fun k ↦ ⟨etaHarmonic_pos k, by simpa using etaHarmonic_le_half k⟩, etaHarmonic_antitone,
    etaHarmonic_not_summable, etaHarmonic_sq_summable, hx_bound,
    isCompositeModel_halfNormSq_zero, isSubdiffKLFun_halfNormSq_zero.1,
    isSubdiffKLFun_halfNormSq_zero.2, hste, htraj, ?_⟩
  intro C h_ae
  have hη0 : etaHarmonic 0 = 1 / 2 := by dsimp only [etaHarmonic]; norm_num
  have hη1 : etaHarmonic 1 = 1 / 4 := by dsimp only [etaHarmonic]; norm_num
  have hx1_true : xCoord 1 true = 0 := by
    dsimp only [xCoord]
    rw [steState_succ, steState_zero, hη0]
    dsimp only [steXi]
    norm_num
  have hx1_false : xCoord 1 false = 181 / 190 := by
    dsimp only [xCoord]
    rw [steState_succ, steState_zero, hη0]
    dsimp only [steXi]
    norm_num
  have hx1_inj : Function.Injective (x 1) := by
    intro a b hab
    have hcoord : xCoord 1 a = xCoord 1 b := by
      have h := congrArg (fun v : E1L4 ↦ v 0) hab
      simpa [x, u1L4] using h
    cases a <;> cases b <;> try rfl
    · exfalso; rw [hx1_false, hx1_true] at hcoord; norm_num at hcoord
    · exfalso; rw [hx1_false, hx1_true] at hcoord; norm_num at hcoord
  have hcomap1 : MeasurableSpace.comap (x 1) inferInstance = ⊤ := by
    rw [eq_top_iff]
    intro s _
    refine ⟨(x 1) '' s, ((Set.toFinite s).image (x 1)).measurableSet,
      Set.preimage_image_eq s hx1_inj⟩
  have hgBar1_true : gBarCoord 1 true = 9 / 5 := by
    dsimp only [gBarCoord, gHatCoord]
    rw [hstate_snd 0 true, hx1_true]
    have hg0 : gBarCoord 0 true = 2 := by
      dsimp only [gBarCoord, gHatCoord, xCoord]
      rw [steState_zero]
      dsimp only [steXi]
      norm_num
    rw [hg0]
    have hξ1 : steXi 1 true = 0 := rfl
    rw [hξ1]
    norm_num
  have hx2_true : xCoord 2 true = -9 / 20 := by
    change xCoord 1 true - etaHarmonic 1 * gBarCoord 1 true = -9 / 20
    rw [hx1_true, hgBar1_true, hη1]
    norm_num
  have hce_id : ∀ g : Bool → ℝ, skewedCoin[g | ⊤] = g := fun g ↦ by
    have hg_sm : StronglyMeasurable[(⊤ : MeasurableSpace Bool)] g :=
      (measurable_of_finite g).stronglyMeasurable
    have hg_int : Integrable g skewedCoin := integrable_bernoulliMeasure true false _ g
    exact MeasureTheory.condExp_of_stronglyMeasurable le_rfl hg_sm hg_int
  rw [hcomap1, hce_id, hce_id] at h_ae
  have hpt : (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 true)).toReal ≤
      (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 true)).toReal -
        etaHarmonic 1 / 4 * ‖(1 / etaHarmonic 1) • (x 1 true - x 2 true)‖ ^ 2 +
      etaHarmonic 1 * ‖gBar 1 true - gBar 1 true‖ ^ 2 +
      etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
      C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 true - x j true‖ ^ 2) := by
    by_contra hnot
    have hae' : ∀ᵐ ω ∂skewedCoin,
        (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 ω)).toReal ≤
          (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 ω)).toReal -
            etaHarmonic 1 / 4 * ‖(1 / etaHarmonic 1) • (x 1 ω - x 2 ω)‖ ^ 2 +
          etaHarmonic 1 * ‖gBar 1 ω - gBar 1 ω‖ ^ 2 +
          etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
          C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 ω - x j ω‖ ^ 2) := h_ae
    rw [MeasureTheory.ae_iff] at hae'
    have hsub : ({true} : Set Bool) ⊆ {ω : Bool | ¬ (
        (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 ω)).toReal ≤
        (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 ω)).toReal -
          etaHarmonic 1 / 4 * ‖(1 / etaHarmonic 1) • (x 1 ω - x 2 ω)‖ ^ 2 +
        etaHarmonic 1 * ‖gBar 1 ω - gBar 1 ω‖ ^ 2 +
        etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
        C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 ω - x j ω‖ ^ 2))} := by
      intro ω hω
      rw [Set.mem_singleton_iff.1 hω]
      exact hnot
    exact skewedCoin_singleton_true_ne_zero (le_antisymm (le_trans (measure_mono hsub) hae'.le)
      bot_le)
  have hPhi_eval : ∀ v : E1L4, (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) v).toReal =
      ‖v‖ ^ 2 / 2 := fun v ↦ by
    rw [TauCeti.erealCompositeObj_zero_right, EReal.toReal_coe]
  rw [hPhi_eval, hPhi_eval] at hpt
  have hx1_norm : ‖x 1 true‖ ^ 2 = 0 := by
    dsimp only [x]; rw [norm_sq_smul_u1L4, hx1_true]; norm_num
  have hx2_norm : ‖x 2 true‖ ^ 2 = 81 / 400 := by
    dsimp only [x]; rw [norm_sq_smul_u1L4, hx2_true]; norm_num
  have hdelta_norm : ‖(1 / etaHarmonic 1) • (x 1 true - x 2 true)‖ ^ 2 = 81 / 25 := by
    have hvec : (1 / etaHarmonic 1) • (x 1 true - x 2 true) = (9 / 5 : ℝ) • u1L4 := by
      dsimp only [x]
      rw [hη1, hx1_true, hx2_true]
      module
    rw [hvec, norm_sq_smul_u1L4]
    norm_num
  have hbundle0 : ∑ j ∈ bundleSet 1 1, ‖x 1 true - x j true‖ ^ 2 = 0 := by
    simp [bundleSet_one]
  rw [hx1_norm, hx2_norm, hdelta_norm, hbundle0, hη1] at hpt
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hpt
  norm_num at hpt

end Lemma4SteDisproof

/-! ### Lemma 4 counterexample under the literal Section 3.1 (`HasBoundedEmaMismatch`) reading -/

section Lemma4EmaDisproof

private noncomputable def fairCoinL4 : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private lemma fairCoinL4_isProb : IsProbabilityMeasure fairCoinL4 := by
  dsimp only [fairCoinL4]
  infer_instance

private def emaC : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => -1 / 4
  | k + 3 => (1 - etaHarmonic (k + 2)) * emaC (k + 2)

private lemma emaC_abs_le (k : ℕ) : |emaC k| ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [emaC]
    | 1 => simp [emaC]
    | 2 => dsimp only [emaC]; norm_num
    | k + 3 =>
      have hrec : emaC (k + 3) = (1 - etaHarmonic (k + 2)) * emaC (k + 2) := rfl
      rw [hrec, abs_mul]
      have hη0 := etaHarmonic_pos (k + 2)
      have hηh := etaHarmonic_le_half (k + 2)
      have h1 : |1 - etaHarmonic (k + 2)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      calc |1 - etaHarmonic (k + 2)| * |emaC (k + 2)|
          ≤ 1 * |emaC (k + 2)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = |emaC (k + 2)| := one_mul _
        _ ≤ 1 := ih (k + 2) (by omega)

/-- **Refutation of Lemma 4 (`ARXIVqmino.tex:252-257`, literal Section 3.1 `HasBoundedEmaMismatch`
reading)**: on `Bool` with fair coin, `H = EuclideanSpace ℝ (Fin 1)`, `f(x) = ‖x‖²/2`, `r = 0`,
`m = 1`, `T_FW = 1`, `ρ = 1`, `β = 9/10`, `η_k = 1 / (2 (k + 1))`, uniformly bounded iterates
(`‖x_k(ω)‖ ≤ 1`), and `ḡ_k` satisfying `HasBoundedEmaMismatch` (`δ = 0`, `σ = 1`), the descent
inequality at `k = 1` fails both `μ`-a.e. and in unconditional expectation (`1 / 32 > -3 / 80`)
for every `C : ℝ`. -/
theorem lemma4_ema_reading_disproof :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (r : EuclideanSpace ℝ (Fin 1) → EReal) (η : ℕ → ℝ) (m T_FW : ℕ)
      (β lam ρ epsZ L ΦStar δ σ : ℝ)
      (x gHat gBar d : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (α : (k : ℕ) → Ω → Fin (bundleLen m k) → ℝ),
      0 < m ∧ 0 < T_FW ∧ 0 < β ∧ β < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ k, 0 < η k ∧ η k ≤ ρ / (2 * L)) ∧ (∀ k, η (k + 1) ≤ η k) ∧
      (¬ Summable η) ∧ Summable (fun k ↦ η k ^ 2) ∧
      (∃ D : ℝ, ∀ k ω, ‖x k ω‖ ≤ D) ∧
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedEmaMismatch μ gradf x gBar δ σ ∧
      (∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω)) ∧
      Integrable (fun ω ↦ (TauCeti.erealCompositeObj f r (x 2 ω)).toReal) μ ∧
      (∀ C : ℝ,
        Integrable (fun ω ↦ (TauCeti.erealCompositeObj f r (x 1 ω)).toReal -
            (η 1 / 4) * ‖(1 / η 1) • (x 1 ω - x 2 ω)‖ ^ 2 +
            η 1 * ‖gBar 1 ω - d 1 ω‖ ^ 2 +
            η 1 * (1 - β) * σ ^ 2 + 2 * η 1 * δ ^ 2 +
            C * (η 1 * L ^ 2 * ∑ j ∈ bundleSet m 1, ‖x 1 ω - x j ω‖ ^ 2)) μ ∧
        (∫ ω, (TauCeti.erealCompositeObj f r (x 1 ω)).toReal -
            (η 1 / 4) * ‖(1 / η 1) • (x 1 ω - x 2 ω)‖ ^ 2 +
            η 1 * ‖gBar 1 ω - d 1 ω‖ ^ 2 +
            η 1 * (1 - β) * σ ^ 2 + 2 * η 1 * δ ^ 2 +
            C * (η 1 * L ^ 2 * ∑ j ∈ bundleSet m 1, ‖x 1 ω - x j ω‖ ^ 2) ∂μ <
          ∫ ω, (TauCeti.erealCompositeObj f r (x 2 ω)).toReal ∂μ) ∧
        ¬ (μ[fun ω ↦ (TauCeti.erealCompositeObj f r (x 2 ω)).toReal |
              MeasurableSpace.comap (x 1) inferInstance] ≤ᵐ[μ]
            fun ω ↦ (TauCeti.erealCompositeObj f r (x 1 ω)).toReal -
              (η 1 / 4) * (μ[fun ω' ↦ ‖(1 / η 1) • (x 1 ω' - x 2 ω')‖ ^ 2 |
                MeasurableSpace.comap (x 1) inferInstance] ω) +
              η 1 * ‖gBar 1 ω - d 1 ω‖ ^ 2 +
              η 1 * (1 - β) * σ ^ 2 + 2 * η 1 * δ ^ 2 +
              C * (η 1 * L ^ 2 * ∑ j ∈ bundleSet m 1, ‖x 1 ω - x j ω‖ ^ 2))) := by
  have : IsProbabilityMeasure fairCoinL4 := fairCoinL4_isProb
  let u : Bool → E1L4 := fun b ↦ if b then u1L4 else -u1L4
  let x : ℕ → Bool → E1L4 := fun k b ↦ emaC k • u b
  let gBar : ℕ → Bool → E1L4
    | 0, _ => 0
    | 1, b => u b
    | k + 2, b => x (k + 2) b
  let gHat : ℕ → Bool → E1L4
    | 0, _ => 0
    | 1, b => (10 : ℝ) • u b
    | k + 2, b => (10 : ℝ) • x (k + 2) b - (9 : ℝ) • gBar (k + 1) b
  let f : E1L4 → ℝ := fun v ↦ ‖v‖ ^ 2 / 2
  have hu_norm : ∀ b, ‖u b‖ = 1 := fun b ↦ by cases b <;> simp [u, norm_u1L4]
  have hx_bound : ∀ k b, ‖x k b‖ ≤ 1 := fun k b ↦ by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, hu_norm b, mul_one]
    exact emaC_abs_le k
  have hx_step : ∀ k b, x (k + 1) b = x k b - etaHarmonic k • gBar k b := by
    intro k b
    cases k with
    | zero =>
      change emaC 1 • u b = emaC 0 • u b - etaHarmonic 0 • (0 : E1L4)
      simp [emaC]
    | succ k =>
      cases k with
      | zero =>
        have hη1 : etaHarmonic 1 = 1 / 4 := by dsimp only [etaHarmonic]; norm_num
        change emaC 2 • u b = emaC 1 • u b - etaHarmonic 1 • u b
        have hc1 : emaC 1 = 0 := rfl
        have hc2 : emaC 2 = -1 / 4 := rfl
        rw [hc1, hc2, hη1]
        module
      | succ k =>
        change emaC (k + 3) • u b = emaC (k + 2) • u b - etaHarmonic (k + 2) • x (k + 2) b
        have hrec : emaC (k + 3) = (1 - etaHarmonic (k + 2)) * emaC (k + 2) := rfl
        dsimp only [x]
        rw [hrec]
        module
  have hgBar_ema : ∀ k b, gBar k b = emaGrad (9 / 10) (fun i ↦ gHat i b) k := by
    intro k b
    induction k with
    | zero =>
      rw [emaGrad_zero]
      change (0 : E1L4) = (1 - 9 / 10 : ℝ) • (0 : E1L4)
      module
    | succ k ih =>
      rw [emaGrad_succ, ← ih]
      cases k with
      | zero =>
        change u b = (9 / 10 : ℝ) • (0 : E1L4) + (1 - 9 / 10 : ℝ) • ((10 : ℝ) • u b)
        module
      | succ k =>
        change x (k + 2) b = (9 / 10 : ℝ) • gBar (k + 1) b +
          (1 - 9 / 10 : ℝ) • ((10 : ℝ) • x (k + 2) b - (9 : ℝ) • gBar (k + 1) b)
        module
  have htraj : ∀ b, IsQMinoTrajectory floorQL4 (0 : E1L4 → EReal) etaHarmonic 1 1 (9 / 10)
      1 1 1 (fun k ↦ x k b) (fun k ↦ gHat k b) (fun k ↦ gBar k b) (fun k ↦ gBar k b)
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := fun b ↦ by
    refine isQMinoTrajectory_one_bundle floorQL4 0 etaHarmonic (9 / 10) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
      etaHarmonic_pos (fun k ↦ x k b) (fun k ↦ gHat k b) (fun k ↦ gBar k b)
      (fun k ↦ gBar k b) (fun k ↦ hgBar_ema k b) (fun _ ↦ rfl) fun k ↦ ?_
    rw [proximalMap_zero_eq]
    exact hx_step k b
  have hema : HasBoundedEmaMismatch fairCoinL4 id x gBar 0 1 := by
    rw [hasBoundedEmaMismatch_iff, hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, le_rfl, one_pos, fun k ↦
      ⟨measurable_of_finite _, fun _ ↦ 0, ?_, ?_, ?_, fun _ ↦ by simp, ?_, ?_⟩⟩
    · exact integrable_bernoulliMeasure true false _ (gBar k)
    · exact integrable_bernoulliMeasure true false _ (fun b ↦ id (x k b) + 0)
    · exact integrable_bernoulliMeasure true false _ _
    · cases k with
      | zero =>
        have h0 : gBar 0 = x 0 := by funext b; simp [gBar, x, emaC]
        have hx_sm : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance] (x 0) :=
          (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
        have hx_int : Integrable (x 0) fairCoinL4 := integrable_bernoulliMeasure true false _ _
        have hce : fairCoinL4[x 0 | MeasurableSpace.comap (x 0) inferInstance] = x 0 :=
          MeasureTheory.condExp_of_stronglyMeasurable (measurable_of_finite _).comap_le hx_sm hx_int
        rw [h0, hce]
        exact Eventually.of_forall fun b ↦ by simp
      | succ k' =>
        cases k' with
        | zero =>
          have hx1 : x 1 = fun _ ↦ (0 : E1L4) := by funext b; simp [x, emaC]
          have hcomap : MeasurableSpace.comap (x 1) inferInstance = ⊥ := by
            rw [hx1]; exact MeasurableSpace.comap_const (0 : E1L4)
          rw [hcomap, MeasureTheory.condExp_bot]
          have hint : ∫ b, gBar 1 b ∂fairCoinL4 = 0 := by
            have h := ProbabilityTheory.integral_bernoulliMeasure true false
              ⟨1 / 2, by norm_num, by norm_num⟩ (gBar 1)
            change ∫ b, gBar 1 b ∂fairCoinL4 = _ at h
            rw [h]
            change (1 / 2 : ℝ) • u true + (1 - (1 / 2 : ℝ)) • u false = 0
            dsimp only [u]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            module
          rw [hint]
          exact Eventually.of_forall fun b ↦ by simp [hx1]
        | succ k'' =>
          have hgb : gBar (k'' + 2) = x (k'' + 2) := rfl
          have hx_sm : StronglyMeasurable[MeasurableSpace.comap (x (k'' + 2)) inferInstance]
              (x (k'' + 2)) := (measurable_iff_comap_le.2 le_rfl).stronglyMeasurable
          have hx_int : Integrable (x (k'' + 2)) fairCoinL4 :=
            integrable_bernoulliMeasure true false _ _
          have hce : fairCoinL4[x (k'' + 2) |
                MeasurableSpace.comap (x (k'' + 2)) inferInstance] = x (k'' + 2) :=
            MeasureTheory.condExp_of_stronglyMeasurable (measurable_of_finite _).comap_le
              hx_sm hx_int
          rw [hgb, hce]
          exact Eventually.of_forall fun b ↦ by simp
    · cases k with
      | zero =>
        have h0 : (fun b ↦ ‖gBar 0 b - (id (x 0 b) + 0)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
          ext b; simp [gBar, x, emaC]
        rw [h0, MeasureTheory.condExp_const (measurable_of_finite _).comap_le]
        exact Eventually.of_forall fun _ ↦ by norm_num
      | succ k' =>
        cases k' with
        | zero =>
          have hx1 : x 1 = fun _ ↦ (0 : E1L4) := by funext b; simp [x, emaC]
          have h1 : (fun b ↦ ‖gBar 1 b - (id (x 1 b) + 0)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
            ext b; simp [gBar, hx1, hu_norm b]
          have hcomap : MeasurableSpace.comap (x 1) inferInstance = ⊥ := by
            rw [hx1]; exact MeasurableSpace.comap_const (0 : E1L4)
          rw [h1, hcomap, MeasureTheory.condExp_bot, integral_const, smul_eq_mul, mul_one,
            measureReal_def, measure_univ, ENNReal.toReal_one]
          exact Eventually.of_forall fun _ ↦ by norm_num
        | succ k'' =>
          have h0 : (fun b ↦ ‖gBar (k'' + 2) b - (id (x (k'' + 2) b) + 0)‖ ^ 2) =
              fun _ ↦ (0 : ℝ) := by
            ext b; simp [gBar]
          rw [h0, MeasureTheory.condExp_const (measurable_of_finite _).comap_le]
          exact Eventually.of_forall fun _ ↦ by norm_num
  refine ⟨Bool, inferInstance, fairCoinL4, inferInstance, floorQL4, f, id, (0 : E1L4 → EReal),
    etaHarmonic, 1, 1, 9 / 10, 1, 1, 1, 1, 0, 0, 1, x, gHat, gBar, gBar,
    fun k _ ↦ fallbackWeight 1 k Nat.one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
    fun k ↦ ⟨etaHarmonic_pos k, by simpa using etaHarmonic_le_half k⟩, etaHarmonic_antitone,
    etaHarmonic_not_summable, etaHarmonic_sq_summable, ⟨1, hx_bound⟩,
    isCompositeModel_halfNormSq_zero, isSubdiffKLFun_halfNormSq_zero.1,
    isSubdiffKLFun_halfNormSq_zero.2, hema, htraj,
    integrable_bernoulliMeasure true false _ _, ?_⟩
  intro C
  have hPhi_eval : ∀ v : E1L4, (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) v).toReal =
      ‖v‖ ^ 2 / 2 := fun v ↦ by
    rw [TauCeti.erealCompositeObj_zero_right, EReal.toReal_coe]
  have hx1_0 : ∀ b, x 1 b = 0 := fun b ↦ by simp [x, emaC]
  have hx2_val : ∀ b, x 2 b = (-1 / 4 : ℝ) • u b := fun b ↦ by
    change emaC 2 • u b = _
    have hc2 : emaC 2 = -1 / 4 := rfl
    rw [hc2]
  have hlhs_eq : (fun b ↦ (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 b)).toReal) =
      fun _ ↦ (1 / 32 : ℝ) := by
    ext b
    rw [hPhi_eval, hx2_val b, norm_smul, Real.norm_eq_abs, hu_norm b, mul_one]
    norm_num
  have hdelta_eq : (fun b ↦ ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext b
    have hη1 : etaHarmonic 1 = 1 / 4 := by dsimp only [etaHarmonic]; norm_num
    rw [hx1_0 b, hx2_val b, hη1]
    have hvec : (1 / (1 / 4 : ℝ)) • ((0 : E1L4) - (-1 / 4 : ℝ) • u b) = u b := by module
    rw [hvec, hu_norm b, one_pow]
  have hrhs_pt : ∀ b,
      (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 b)).toReal -
        (etaHarmonic 1 / 4) * ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2 +
        etaHarmonic 1 * ‖gBar 1 b - gBar 1 b‖ ^ 2 +
        etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
        C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 b - x j b‖ ^ 2) =
        -3 / 80 := fun b ↦ by
    rw [hPhi_eval, hx1_0 b]
    have hdn : ‖(1 / etaHarmonic 1) • ((0 : E1L4) - x 2 b)‖ ^ 2 = 1 := by
      have := congrFun hdelta_eq b
      simpa [hx1_0 b] using this
    rw [hdn]
    have hbundle : ∑ j ∈ bundleSet 1 1, ‖(0 : E1L4) - x j b‖ ^ 2 = 0 := by
      simp [bundleSet_one, hx1_0 b]
    rw [hbundle]
    have hη1 : etaHarmonic 1 = 1 / 4 := by dsimp only [etaHarmonic]; norm_num
    rw [hη1]
    norm_num
  have h1_int : ∫ _ : Bool, (1 : ℝ) ∂fairCoinL4 = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  refine ⟨integrable_bernoulliMeasure true false _ _, ?_, fun h_ae ↦ ?_⟩
  · have hleft : ∫ b, (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 b)).toReal ∂fairCoinL4 =
        1 / 32 := by
      rw [hlhs_eq, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    have hright : ∫ b, (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 b)).toReal -
          (etaHarmonic 1 / 4) * ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2 +
          etaHarmonic 1 * ‖gBar 1 b - gBar 1 b‖ ^ 2 +
          etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
          C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 b - x j b‖ ^ 2)
          ∂fairCoinL4 = -3 / 80 := by
      have hfn : (fun b ↦ (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 1 b)).toReal -
            (etaHarmonic 1 / 4) * ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2 +
            etaHarmonic 1 * ‖gBar 1 b - gBar 1 b‖ ^ 2 +
            etaHarmonic 1 * (1 - 9 / 10) * 1 ^ 2 + 2 * etaHarmonic 1 * 0 ^ 2 +
            C * (etaHarmonic 1 * 1 ^ 2 * ∑ j ∈ bundleSet 1 1, ‖x 1 b - x j b‖ ^ 2)) =
          fun _ ↦ (-3 / 80 : ℝ) := funext hrhs_pt
      rw [hfn, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    rw [hleft, hright]
    norm_num
  · have hcomap1 : MeasurableSpace.comap (x 1) inferInstance = ⊥ := by
      have hx1 : x 1 = fun _ ↦ (0 : E1L4) := funext hx1_0
      rw [hx1]; exact MeasurableSpace.comap_const (0 : E1L4)
    have hce_lhs : fairCoinL4[fun b ↦
          (TauCeti.erealCompositeObj f (0 : E1L4 → EReal) (x 2 b)).toReal |
          MeasurableSpace.comap (x 1) inferInstance] = fun _ ↦ (1 / 32 : ℝ) := by
      rw [hlhs_eq, hcomap1, MeasureTheory.condExp_bot, integral_const, smul_eq_mul, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_mul]
    have hce_delta : fairCoinL4[fun b ↦ ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2 |
          MeasurableSpace.comap (x 1) inferInstance] = fun _ ↦ (1 : ℝ) := by
      rw [hdelta_eq, hcomap1, MeasureTheory.condExp_bot, h1_int]
    rw [hce_lhs, hce_delta] at h_ae
    have hpt : (1 / 32 : ℝ) ≤ -3 / 80 := by
      have hae' : ∀ᵐ b ∂fairCoinL4, (1 / 32 : ℝ) ≤ -3 / 80 := by
        filter_upwards [h_ae] with b hb
        have hr := hrhs_pt b
        have hdn : ‖(1 / etaHarmonic 1) • (x 1 b - x 2 b)‖ ^ 2 = 1 := congrFun hdelta_eq b
        rw [hdn] at hr
        linarith
      rw [MeasureTheory.ae_iff] at hae'
      by_contra _
      have hall : {b : Bool | ¬ (1 / 32 : ℝ) ≤ -3 / 80} = Set.univ := by ext b; norm_num
      rw [hall, measure_univ] at hae'
      exact one_ne_zero hae'
    norm_num at hpt

end Lemma4EmaDisproof

end

end Papers.arxiv_2610_00738
