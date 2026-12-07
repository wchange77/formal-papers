module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Das, Ian Briggs, Ganesh
   Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy, "An Abstraction-guided Approach to
   Scalable and Rigorous Floating-Point Error Analysis", arXiv:2004.11960 (v1),
   https://arxiv.org/abs/2004.11960. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import «Papers».arxiv_2004_11960.ErrorAnalysis

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repairs for Compiled Source Discrepancies

This module provides compiling, genuine-carrier counterexamples and sharp repairs for the
mathematical discrepancies identified in the compiled LaTeX source of `arXiv:2004.11960v1`
(documented in `README.md`, `## Formalization Notes`):

1. **Product vs. sum of path-strength error contributions (`contributions.tex:337-343`)**:
   the text writes `Π_{i=1}^K 𝒮_i · ℰrr_i` instead of `∑_{i=1}^K 𝒮_i · ℰrr_i`. For `K = 2`
   nodes each with `𝒮_i = 1` and `|ℰrr_i| = u = 2 ^ (-53)`, the product evaluates to `u² < 2u`,
   underestimating the true additive error bound by a factor of `2 ^ 54`.
2. **Outer absolute value in Eq. `(11)` (`error-analysis.tex:249-252`)**:
   for the ground-abstracted nodes `α`, the text prints `|∑_{s_j ∈ α} (∂s_n/∂s_j) E^{tr}(s_i)|`.
   Because `E^{tr}(s_j)` is a magnitude bound `|e_{s_j}| ≤ E^{tr}(s_j)`, opposing partials
   can cancel inside the sum if absolute values are placed outside, yielding `0` on a concrete
   3-step `StraightLineProgram` whose true error is `2 * u`.
3. **FFT `L^∞` numerical prefactor (`fft.tex:59-63`)**:
   for `N = 1024`, input samples with components in `[0, 1]` (giving `|z_k| ≤ √2`),
   `B = 30.99 * u`, and `u = 2 ^ (-53)`, Equation `(14)` gives
   `B * N * √2 ≈ 44878.31 * u ≈ 4.98e-12` (matching line 63), whereas line 60 prints `78200 u`
   (which at `u = 2 ^ (-53)` exceeds `8.68e-12`).
4. **Relative error denominator sign and precision-bits orientation (`fdtd-rel-error.tex:14, 40`)**:
   - Writing `re(f) = |f - f̃| / f` without `|f|` yields `-u < 0` when `f = -2` and
     `f̃ = -2(1 + u)`.
   - Writing `p - log₂(re(f) / u)` yields `p - k` (accurate bits retained) rather than `k`
     (bits lost) when `re(f) = 2^k * u`.

## Main declarations

- `Papers.arxiv_2004_11960.erratum_product_vs_sum_counterexample`: counterexample to the
  product aggregation formula in `contributions.tex:337-343`.
- `Papers.arxiv_2004_11960.erratum_concolic_alpha_abs_counterexample`: concrete
  `StraightLineProgram` counterexample showing why Eq. `(11)` (`error-analysis.tex:249-252`)
  requires inner absolute values `∑_{k ∈ α} |∂s_n/∂s_k| * E_tr k`.
- `Papers.arxiv_2004_11960.erratum_fft_prefactor_discrepancy`: verification of
  `30.99 * 1024 * √2 < 44880 < 78200` and `78200 * 2 ^ (-53) > 8.68e-12`.
- `Papers.arxiv_2004_11960.erratum_rel_error_negative_denominator`: counterexample showing
  `|f - f̃| / f < 0` for negative `f`.
- `Papers.arxiv_2004_11960.erratum_bits_lost_orientation`: exact evaluation showing
  `p - log₂(re / u) = p - k` whereas `log₂(re / u) = k`.

## Source correspondence

- `contributions.tex`: lines 337–343.
- `error-analysis.tex`: lines 249–252 (Equation `(11)`).
- `fft.tex`: lines 59–63.
- `fdtd-rel-error.tex`: lines 14, 40.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2004_11960

open FloatingPoint

/-- Counterexample to the product aggregation formula `∏_{i=1}^K |𝒮_i · ℰrr_i|` in
`contributions.tex:337-343`: for `K = 2` nodes with effective path strengths `S 0 = S 1 = 1` and
local errors `err 0 = err 1 = binary64UnitRoundoff = 2 ^ (-53)`, the product formula yields
`u ^ 2`, which is strictly smaller than the true total error `∑_{i=1}^2 S i * err i = 2 * u`. -/
theorem erratum_product_vs_sum_counterexample :
    let u : ℝ := binary64UnitRoundoff
    let S : Fin 2 → ℝ := fun _ ↦ 1
    let err : Fin 2 → ℝ := fun _ ↦ u
    (∏ i : Fin 2, |S i * err i|) < |∑ i : Fin 2, S i * err i| ∧
      (∏ i : Fin 2, |S i * err i|) = u ^ 2 ∧
      |∑ i : Fin 2, S i * err i| = 2 * u := by
  intro u S err
  have hu_pos : 0 < u := by
    dsimp [u]
    rw [binary64UnitRoundoff_def]
    exact unitRoundoff_pos 53
  have hu_lt_one : u < 1 := by
    dsimp [u]
    rw [binary64UnitRoundoff_def]
    linarith [unitRoundoff_le_half (p := 53) (by norm_num)]
  have hprod : (∏ i : Fin 2, |S i * err i|) = u ^ 2 := by
    simp [S, err, abs_of_pos hu_pos, sq]
  have hsum : |∑ i : Fin 2, S i * err i| = 2 * u := by
    simp only [Fin.sum_univ_two, S, err, one_mul]
    rw [abs_of_pos (by linarith)]
    ring
  refine ⟨?_, hprod, hsum⟩
  rw [hprod, hsum]
  nlinarith

/-- Concrete `StraightLineProgram 0 3` counterexample to placing outer absolute-value bars over
the ground-abstracted `α`-sum in Eq. `(11)` (`error-analysis.tex:249-252`): for `s_0 = 1`,
`s_1 = 1`, `s_2 = s_0 - s_1`, rounding perturbations `δ = ![u, -u, 0]` (`u = binary64UnitRoundoff`),
abstracted set `α = {0, 1}`, and sound error bounds `E_tr _ = u`, the printed outer-abs term
`|∑ k ∈ α, (∂s_2 / ∂s_k) * E_tr k|` cancels to `0`, strictly below the true error
`|totalError 2| = 2 * u` bounded by `abs_totalError_concolic_partition_le`. -/
theorem erratum_concolic_alpha_abs_counterexample :
    let u : ℝ := binary64UnitRoundoff
    let slp : StraightLineProgram 0 3 :=
      { stepFn := fun i _ s ↦
          if h2 : i = 2 then s ⟨0, by subst h2; decide⟩ - s ⟨1, by subst h2; decide⟩
          else 1 }
    let x : Fin 0 → ℝ := fun i ↦ i.elim0
    let δ : Fin 3 → ℝ := ![u, -u, 0]
    let isAbstracted : Fin 3 → Bool := ![true, true, false]
    let E_tr : Fin 3 → ℝ := fun _ ↦ u
    let α := Finset.univ.filter fun k : Fin (2 : Fin 3) ↦
      isAbstracted ⟨k.1, lt_trans k.2 (by decide)⟩
    (∀ k : Fin (2 : Fin 3), isAbstracted ⟨k.1, lt_trans k.2 (by decide)⟩ = true →
        |totalError slp x x δ ⟨k.1, lt_trans k.2 (by decide)⟩| ≤
          E_tr ⟨k.1, lt_trans k.2 (by decide)⟩) ∧
      |∑ k ∈ α, stepNodePartial slp x 2 k * E_tr ⟨k.1, lt_trans k.2 (by decide)⟩| = 0 ∧
      |totalError slp x x δ 2| = 2 * u ∧
      (0 : ℝ) < |totalError slp x x δ 2| := by
  intro u slp x δ isAbstracted E_tr α
  have hu_pos : 0 < u := by
    dsimp [u]; rw [binary64UnitRoundoff_def]; exact unitRoundoff_pos 53
  have hs0_ex : evalExact slp x 0 = 1 := by rw [evalExact_apply]; simp [slp]
  have hs1_ex : evalExact slp x 1 = 1 := by rw [evalExact_apply]; simp [slp]
  have hs2_ex : evalExact slp x 2 = 0 := by
    rw [evalExact_apply]; dsimp [slp]
    rw [causalPrefix_apply, causalPrefix_apply]
    change evalExact slp x 0 - evalExact slp x 1 = 0
    rw [hs0_ex, hs1_ex, sub_self]
  have hs0_rnd : evalRounded slp x δ 0 = 1 + u := by
    rw [evalRounded_apply]; simp [slp, δ]
  have hs1_rnd : evalRounded slp x δ 1 = 1 - u := by
    rw [evalRounded_apply]; simp [slp, δ]; ring
  have hs2_rnd : evalRounded slp x δ 2 = 2 * u := by
    rw [evalRounded_apply]; dsimp [slp]
    rw [causalPrefix_apply, causalPrefix_apply]
    change (evalRounded slp x δ 0 - evalRounded slp x δ 1) * (1 + δ 2) = 2 * u
    rw [hs0_rnd, hs1_rnd]; simp [δ]; ring
  have hp : stepNodePartial slp x 2 ⟨0, by decide⟩ = 1 ∧
      stepNodePartial slp x 2 ⟨1, by decide⟩ = -1 := by
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 : Fin 3) ↦ ℝ)
    have hfn : (fun s' : Fin (2 : Fin 3) → ℝ ↦ slp.stepFn 2 x s') =
        fun s' ↦ s' ⟨0, by decide⟩ - s' ⟨1, by decide⟩ := rfl
    have hdiff : HasFDerivAt (fun s' : Fin (2 : Fin 3) → ℝ ↦ slp.stepFn 2 x s')
        (pr ⟨0, by decide⟩ - pr ⟨1, by decide⟩) (causalPrefix (evalExact slp x) 2) := by
      rw [hfn]; exact (pr ⟨0, by decide⟩).hasFDerivAt.sub (pr ⟨1, by decide⟩).hasFDerivAt
    refine ⟨?_, ?_⟩
    · rw [stepNodePartial_def, hdiff.fderiv]; simp [pr]
    · rw [stepNodePartial_def, hdiff.fderiv]; simp [pr]
  have hE : ∀ k : Fin (2 : Fin 3), isAbstracted ⟨k.1, lt_trans k.2 (by decide)⟩ = true →
      |totalError slp x x δ ⟨k.1, lt_trans k.2 (by decide)⟩| ≤
        E_tr ⟨k.1, lt_trans k.2 (by decide)⟩ := by
    intro k _
    fin_cases k
    · change |totalError slp x x δ 0| ≤ u
      rw [totalError_def, hs0_rnd, hs0_ex, add_sub_cancel_left, abs_of_pos hu_pos]
    · change |totalError slp x x δ 1| ≤ u
      rw [totalError_def, hs1_rnd, hs1_ex, show 1 - u - 1 = -u by ring, abs_neg,
        abs_of_pos hu_pos]
  have hα_univ : α = Finset.univ := by
    ext k; fin_cases k <;> simp [α, isAbstracted]
  have hα_sum : |∑ k ∈ α, stepNodePartial slp x 2 k *
      E_tr ⟨k.1, lt_trans k.2 (by decide)⟩| = 0 := by
    rw [hα_univ,
      show (Finset.univ : Finset (Fin (2 : Fin 3))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} by decide,
      Finset.sum_pair (by decide), hp.1, hp.2]
    dsimp [E_tr]; norm_num
  have htot2 : |totalError slp x x δ 2| = 2 * u := by
    rw [totalError_def, hs2_rnd, hs2_ex, sub_zero, abs_of_pos (by linarith)]
  exact ⟨hE, hα_sum, htot2, by rw [htot2]; linarith⟩

/-- Numerical discrepancy in `fft.tex:60`: for `N = 1024`, `B = 30.99 * u`, and `u = 2 ^ (-53)`,
the analytical prefactor `30.99 * 1024 * √2` is strictly below `44880` (so `B * N * √2 < 4.99e-12`,
consistent with `4.98E-12` in `fft.tex:63`), whereas `78200 * u > 8.68e-12`. -/
theorem erratum_fft_prefactor_discrepancy :
    let u : ℝ := binary64UnitRoundoff
    (30.99 : ℝ) * 1024 * Real.sqrt 2 < 44880 ∧
      (30.99 : ℝ) * 1024 * Real.sqrt 2 * u < (4.99 : ℝ) * 10 ^ (-12 : ℤ) ∧
      (8.68 : ℝ) * 10 ^ (-12 : ℤ) < 78200 * u := by
  intro u
  have hsqrt : Real.sqrt 2 < (1.41422 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpref : (30.99 : ℝ) * 1024 * Real.sqrt 2 < 44880 := by
    calc (30.99 : ℝ) * 1024 * Real.sqrt 2
        < (30.99 : ℝ) * 1024 * (1.41422 : ℝ) :=
          mul_lt_mul_of_pos_left hsqrt (by norm_num)
      _ < 44880 := by norm_num
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := by
    dsimp [u]
    exact binary64UnitRoundoff_eq
  refine ⟨hpref, ?_, ?_⟩
  · have hu_pos : 0 < u := by rw [hu_eq]; positivity
    calc (30.99 : ℝ) * 1024 * Real.sqrt 2 * u
        < 44880 * u := mul_lt_mul_of_pos_right hpref hu_pos
      _ = 44880 * (2 : ℝ) ^ (-53 : ℤ) := by rw [hu_eq]
      _ < (4.99 : ℝ) * 10 ^ (-12 : ℤ) := by norm_num
  · rw [hu_eq]
    norm_num

/-- Counterexample to the signed relative error formula `|f - f̃| / f` in `fdtd-rel-error.tex:14`:
when `f = -2 < 0` and `f̃ = -2 * (1 + u)` with `u = 2 ^ (-53) > 0`, the unguarded quotient
`|f - f̃| / f` equals `-u < 0`, whereas the true relative error `|f - f̃| / |f|` equals `u > 0`. -/
theorem erratum_rel_error_negative_denominator :
    let u : ℝ := binary64UnitRoundoff
    let f : ℝ := -2
    let f_tilde : ℝ := -2 * (1 + u)
    |f - f_tilde| / f = -u ∧ |f - f_tilde| / f < 0 ∧ |f - f_tilde| / |f| = u := by
  intro u f f_tilde
  have hu_pos : 0 < u := by
    dsimp [u]
    rw [binary64UnitRoundoff_def]
    exact unitRoundoff_pos 53
  have hdiff : |f - f_tilde| = 2 * u := by
    dsimp [f, f_tilde]
    have : -2 - -2 * (1 + u) = 2 * u := by ring
    rw [this, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff]; dsimp [f]; field_simp
  · rw [hdiff]; dsimp [f]; linarith
  · rw [hdiff]; dsimp [f]; norm_num

/-- Orientation check for `fdtd-rel-error.tex:40`: when `re = 2 ^ k * u` (`k` bits of precision
lost relative to unit round-off `u > 0`), `p - log₂(re / u) = p - k` (accurate bits retained),
whereas `log₂(re / u) = k` (precision bits lost). -/
theorem erratum_bits_lost_orientation (p k : ℕ) {u : ℝ} (hu : 0 < u) :
    let relErr : ℝ := (2 : ℝ) ^ k * u
    (p : ℝ) - Real.logb 2 (relErr / u) = (p : ℝ) - (k : ℝ) ∧
      Real.logb 2 (relErr / u) = (k : ℝ) := by
  intro relErr
  have hdiv : relErr / u = (2 : ℝ) ^ k := by
    dsimp [relErr]
    exact mul_div_cancel_right₀ _ hu.ne'
  have hlog : Real.logb 2 (relErr / u) = (k : ℝ) := by
    rw [hdiv, ← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  exact ⟨by rw [hlog], hlog⟩

end Papers.arxiv_2004_11960
