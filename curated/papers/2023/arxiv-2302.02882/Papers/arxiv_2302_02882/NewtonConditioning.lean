module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02882.DirectJacobian
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Newton Jacobian Conditioning, Smooth Counterexample, and Benchmark Stiff Identities

This module continues `Papers.arxiv_2302_02882.DirectJacobian` (which formalizes Sections 3.1–3.2
up to the two-variable implicit Taylor `r = 2` Newton Jacobian and determinant expansion) and
completes the Section 3.2 conditioning analysis (`sec_newton_stability.tex`) of Chouchoulis and
Schütz (`arXiv:2302.02882v1`):

1. **Proposition 3 norm and repaired condition-number bounds**: unconditional two-parameter uniform
   and fixed-step `O(Δt² / ε²)` bounds on `‖F'‖₁`, together with pointwise and uniform-regime
   `O(ε⁻¹)` bounds on `cond₁(F')` when the leading `ε⁻³` determinant factor `(Dg)(u, v) · g(u, v)`
   (`twoVarDetFactor g u v * g (u, v)`) is bounded away from zero.
2. **Smooth uniformly bounded counterexample (`g(u, v) = sin v`)**:
   `counterexampleSinStiff` is `C^∞` on `ℝ × ℝ` with all iterated Fréchet derivatives bounded in
   norm by `1`, has nonsingular Jacobian `F'` for all `ε > 0` at `α = 0, Δt = 1, (u, v) = (0, π/6)`,
   and satisfies `cond₁(F') = Θ(ε⁻²)` (hence `¬ cond₁(F') = O(ε⁻¹)`) as `ε → 0⁺` because `Dg = 0`.
3. **Remark 6 (part 2) analytical identities for Pareschi–Russo and van der Pol**:
   `prStiffTerm` satisfies `Dg = 0` and `det(F') = O(ε⁻²)`; `vdpStiffTerm` satisfies
   `Dg(y₁, y₂) = 2 y₁ (1 - y₁²)`, furnishes a concrete non-vacuity witness at `(2, 1)` where
   `(Dg) · g ≠ 0` and `cond₁(F') = O(ε⁻¹)`, and satisfies `det(F') = O(ε⁻²)` along bounded
   well-prepared trajectories with `g(u(ε), v(ε)) = O(ε)`.

## Main declarations

* `maxColL1Norm_taylor2TwoVarJacobian_le_uniform`, `maxColL1Norm_taylor2TwoVarJacobian_isBigO`,
  `l1CondNumber_taylor2TwoVarJacobian_isBigO`, `l1CondNumber_taylor2TwoVarJacobian_uniform`,
  `fderivMatrix_taylor2TwoVarSystem_eq_jacobian`.
* `counterexampleSinStiff`, `contDiff_counterexampleSinStiff`,
  `norm_iteratedFDeriv_counterexampleSinStiff_le`, `counterexampleSinStiff_partials_bounded`,
  `det_taylor2TwoVarJacobian_counterexampleSinStiff`,
  `isUnit_taylor2TwoVarJacobian_counterexampleSinStiff`,
  `l1CondNumber_counterexampleSinStiff_lower_bound`,
  `l1CondNumber_counterexampleSinStiff_isTheta`,
  `not_l1CondNumber_counterexampleSinStiff_isBigO_inv`, `proposition3_counterexample_fderiv`.
* `prStiffTerm`, `twoVarDetFactor_prStiffTerm`, `det_taylor2TwoVarJacobian_prStiffTerm_isBigO`,
  `vdpStiffTerm`, `twoVarDetFactor_vdpStiffTerm`, `vdpStiffTerm_prop3_nonvacuity_witness`,
  `vdpStiffTerm_prop3_fderiv_witness`,
  `det_taylor2TwoVarJacobian_vdpStiffTerm_isBigO_of_wellPrepared`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (,
  lines 1221–1282): Proposition 3 `ℓ¹`-norm and repaired `O(ε⁻¹)` condition-number bounds, plus
  `counterexampleSinStiff` witnessing `Θ(ε⁻²)` growth when `(Dg) · g = 0`.
* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (Remark 6 part 1, lines 1229–1232, and Remark 6
  part 2, lines 1285–1293): `Dg = 0` and `det(F') = O(ε⁻²)` for Pareschi–Russo, and
  `Dg = 2 y₁ (1 - y₁²)` plus well-prepared `det(F') = O(ε⁻²)` scaling for van der Pol.

## Formalization Notes

* `arXiv:2302.02882v1`, `sec_newton_stability.tex` (,
  lines 1221–1226 and 1275–1280): the estimate `cond(F') = O(ε⁻¹)` in the proof divides by the
  `O(ε⁻³)` leading determinant term `(1 / 4) (Δt⁴ / ε³) (Dg)(u, v) g(u, v)` from
  `\eqref{eq:taylor2_analyticalDer}`, and therefore requires `(Dg)(u, v) · g(u, v)`
  (`twoVarDetFactor g u v * g (u, v)`) to be bounded away from zero. As noted in Remark 6 part 2,
  `Dg` can vanish even when `g` and all of its partial derivatives are globally `O(1)`: for
  `counterexampleSinStiff` (`g(u, v) = sin v`) at `α = 0, Δt = 1, (u, v) = (0, π / 6)`, `Dg = 0`
  and `cond₁(F') = Θ(ε⁻²)` (`l1CondNumber_counterexampleSinStiff_isTheta`,
  `not_l1CondNumber_counterexampleSinStiff_isBigO_inv`). The repaired `O(ε⁻¹)` bounds under
  `(Dg) · g ≠ 0` are proved in `l1CondNumber_taylor2TwoVarJacobian_isBigO` and
  `l1CondNumber_taylor2TwoVarJacobian_uniform`.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset Matrix NumericalAnalysis Set
open scoped ContDiff Topology

/-! ### 1. Proposition 3: Norm Bound and Repaired `O(ε⁻¹)` Conditioning -/

section Proposition3Analysis

private lemma abs_mul_le_of_le {a b A B : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hA

private lemma abs_pow_le_of_le {a A : ℝ} (ha : |a| ≤ A) (k : ℕ) : |a ^ k| ≤ A ^ k := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha k

private lemma taylor2TwoVarJacobian_00 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) :
    taylor2TwoVarJacobian α g Δt ε u v 0 0 =
      1 + (α / 2) * Δt ^ 2 + (1 / 2) * (Δt ^ 2 / ε) * partialU g (u, v) := rfl

private lemma taylor2TwoVarJacobian_01 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) :
    taylor2TwoVarJacobian α g Δt ε u v 0 1 =
      -Δt + (1 / 2) * (Δt ^ 2 / ε) * partialV g (u, v) := rfl

private lemma taylor2TwoVarJacobian_10 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) :
    taylor2TwoVarJacobian α g Δt ε u v 1 0 =
      -α * Δt - (Δt / ε) * partialU g (u, v) +
        (1 / 2) * (Δt ^ 2 / ε) *
          (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v))) +
        (1 / 2) * (Δt ^ 2 / ε ^ 2) *
          (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v)) := rfl

private lemma taylor2TwoVarJacobian_11 (α : ℝ) (g : ℝ × ℝ → ℝ) (Δt ε u v : ℝ) :
    taylor2TwoVarJacobian α g Δt ε u v 1 1 =
      1 - (Δt / ε) * partialV g (u, v) + (α / 2) * Δt ^ 2 +
        (1 / 2) * (Δt ^ 2 / ε) *
          (partialUV g (u, v) * v + partialU g (u, v) + α * partialVV g (u, v) * u) +
        (1 / 2) * (Δt ^ 2 / ε ^ 2) *
          (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2) := rfl

private lemma maxColL1Norm_taylor2TwoVarJacobian_le_abs
    {α Δt ε u v B : ℝ} {g : ℝ × ℝ → ℝ}
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hε_le_abs : ε ≤ |Δt|) (hB : 0 ≤ B)
    (hg : |g (u, v)| ≤ B) (hgu : |partialU g (u, v)| ≤ B) (hgv : |partialV g (u, v)| ≤ B)
    (hguu : |partialUU g (u, v)| ≤ B) (hguv : |partialUV g (u, v)| ≤ B)
    (hgvv : |partialVV g (u, v)| ≤ B) :
    Matrix.maxColL1Norm (taylor2TwoVarJacobian α g Δt ε u v) ≤
      (2 + (3 / 2 : ℝ) * |α| + 2 * B +
        (1 / 2 : ℝ) * (B * |v| + |α| * B * |u| + |α| * B) + B ^ 2) * (Δt ^ 2 / ε ^ 2) := by
  have hdt_abs_pos : 0 < |Δt| := lt_of_lt_of_le hε_pos hε_le_abs
  have hr_ge : 1 ≤ |Δt| / ε := (one_le_div hε_pos).mpr hε_le_abs
  set M : ℝ := Δt ^ 2 / ε ^ 2
  have hM_eq : M = (|Δt| / ε) ^ 2 := by rw [div_pow, sq_abs]
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have h1_le : (1 : ℝ) ≤ M := by rw [hM_eq]; nlinarith
  have hdt2e_le : Δt ^ 2 / ε ≤ M := by
    rw [div_le_div_iff₀ hε_pos (pow_pos hε_pos 2)]
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [sq_nonneg Δt]
  have hdt_le : |Δt| ≤ M := by
    have h1 : |Δt| ≤ |Δt| * (|Δt| / ε) := le_mul_of_one_le_right hdt_abs_pos.le hr_ge
    have h2 : |Δt| * (|Δt| / ε) = Δt ^ 2 / ε := by rw [← mul_div_assoc, ← sq, sq_abs]
    linarith
  have hdt2_le : Δt ^ 2 ≤ M := by
    rw [le_div_iff₀ (pow_pos hε_pos 2)]
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg Δt]
  have hdte_abs : |Δt / ε| ≤ M := by
    rw [abs_div, abs_of_pos hε_pos, hM_eq]; nlinarith
  have hhalf_dt2e : |(1 / 2 : ℝ) * (Δt ^ 2 / ε)| ≤ (1 / 2) * M := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hhalf_M : |(1 / 2 : ℝ) * M| ≤ (1 / 2) * M := by
    rw [abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * M)]
  have hαdt2 : |(α / 2) * Δt ^ 2| ≤ (1 / 2) * |α| * M := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg Δt)]
    have := mul_le_mul_of_nonneg_left hdt2_le (by positivity : 0 ≤ |α| / 2)
    linarith
  rw [maxColL1Norm_finTwo, taylor2TwoVarJacobian_00, taylor2TwoVarJacobian_01,
    taylor2TwoVarJacobian_10, taylor2TwoVarJacobian_11]
  have hJ00 : |1 + (α / 2) * Δt ^ 2 + (1 / 2) * (Δt ^ 2 / ε) * partialU g (u, v)| ≤
      (1 + (1 / 2) * |α| + (1 / 2) * B) * M := by
    set s2 := (α / 2) * Δt ^ 2
    set s3 := (1 / 2) * (Δt ^ 2 / ε) * partialU g (u, v)
    have ht3 := abs_mul_le_of_le (by positivity) hhalf_dt2e hgu
    have htr1 := abs_add_le (1 : ℝ) s2
    rw [abs_one] at htr1
    have htr2 := abs_add_le (1 + s2) s3
    linarith
  have hJ01 : |-Δt + (1 / 2) * (Δt ^ 2 / ε) * partialV g (u, v)| ≤ (1 + (1 / 2) * B) * M := by
    set s2 := (1 / 2) * (Δt ^ 2 / ε) * partialV g (u, v)
    have ht2 := abs_mul_le_of_le (by positivity) hhalf_dt2e hgv
    have htr := abs_add_le (-Δt) s2
    rw [abs_neg] at htr
    linarith
  have hJ10 : |-α * Δt - (Δt / ε) * partialU g (u, v) +
        (1 / 2) * (Δt ^ 2 / ε) *
          (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v))) +
        (1 / 2) * (Δt ^ 2 / ε ^ 2) *
          (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))| ≤
      (|α| + B + (1 / 2) * (B * |v| + |α| * (B * |u| + B)) + B ^ 2) * M := by
    have hA : |partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v))| ≤
        B * |v| + |α| * (B * |u| + B) :=
      (abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le hB hguu le_rfl)
        (abs_mul_le_of_le (abs_nonneg α) le_rfl
          ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le hB hguv le_rfl) hgv))))
    have hB2 : |partialUV g (u, v) * g (u, v) +
        partialU g (u, v) * partialV g (u, v)| ≤ 2 * B ^ 2 := by
      have h1 := abs_mul_le_of_le hB hguv hg
      have h2 := abs_mul_le_of_le hB hgu hgv
      have := abs_add_le (partialUV g (u, v) * g (u, v)) (partialU g (u, v) * partialV g (u, v))
      nlinarith
    have ht1 : |-α * Δt| ≤ |α| * M := by rw [abs_mul, abs_neg]; gcongr
    have ht2 := abs_mul_le_of_le hM_pos.le hdte_abs hgu
    have ht3 := abs_mul_le_of_le (by positivity) hhalf_dt2e hA
    have ht4 := abs_mul_le_of_le (by positivity) hhalf_M hB2
    set s1 := -α * Δt
    set s2 := (Δt / ε) * partialU g (u, v)
    set s3 := (1 / 2) * (Δt ^ 2 / ε) *
      (partialUU g (u, v) * v + α * (partialUV g (u, v) * u + partialV g (u, v)))
    set s4 := (1 / 2) * (Δt ^ 2 / ε ^ 2) *
      (partialUV g (u, v) * g (u, v) + partialU g (u, v) * partialV g (u, v))
    have htr1 := abs_sub s1 s2
    have htr2 := abs_add_le (s1 - s2) s3
    have htr3 := abs_add_le (s1 - s2 + s3) s4
    linarith
  have hJ11 : |1 - (Δt / ε) * partialV g (u, v) + (α / 2) * Δt ^ 2 +
        (1 / 2) * (Δt ^ 2 / ε) *
          (partialUV g (u, v) * v + partialU g (u, v) + α * partialVV g (u, v) * u) +
        (1 / 2) * (Δt ^ 2 / ε ^ 2) *
          (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)| ≤
      (1 + B + (1 / 2) * |α| + (1 / 2) * (B * |v| + B + |α| * B * |u|) + B ^ 2) * M := by
    have hA : |partialUV g (u, v) * v + partialU g (u, v) + α * partialVV g (u, v) * u| ≤
        B * |v| + B + |α| * B * |u| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (abs_mul_le_of_le hB hguv le_rfl) hgu))
        (abs_mul_le_of_le (by positivity) (abs_mul_le_of_le (abs_nonneg α) le_rfl hgvv) le_rfl))
    have hB2 : |partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2| ≤ 2 * B ^ 2 := by
      have h1 := abs_mul_le_of_le hB hgvv hg
      have h2 := abs_pow_le_of_le hgv 2
      have := abs_add_le (partialVV g (u, v) * g (u, v)) ((partialV g (u, v)) ^ 2)
      nlinarith
    have ht2 := abs_mul_le_of_le hM_pos.le hdte_abs hgv
    have ht4 := abs_mul_le_of_le (by positivity) hhalf_dt2e hA
    have ht5 := abs_mul_le_of_le (by positivity) hhalf_M hB2
    set s2 := (Δt / ε) * partialV g (u, v)
    set s3 := (α / 2) * Δt ^ 2
    set s4 := (1 / 2) * (Δt ^ 2 / ε) *
      (partialUV g (u, v) * v + partialU g (u, v) + α * partialVV g (u, v) * u)
    set s5 := (1 / 2) * (Δt ^ 2 / ε ^ 2) *
      (partialVV g (u, v) * g (u, v) + (partialV g (u, v)) ^ 2)
    have htr1 := abs_sub (1 : ℝ) s2
    rw [abs_one] at htr1
    have htr2 := abs_add_le (1 - s2) s3
    have htr3 := abs_add_le (1 - s2 + s3) s4
    have htr4 := abs_add_le (1 - s2 + s3 + s4) s5
    linarith
  have he1 : 0 ≤ (1 + (1 / 2 : ℝ) * B) * M := by positivity
  have he2 : 0 ≤ (|α| + (1 / 2 : ℝ) * (|α| * B)) * M := by positivity
  exact max_le (by linarith [add_le_add hJ00 hJ10]) (by linarith [add_le_add hJ01 hJ11])

/-- Uniform two-parameter induced `ℓ¹`-norm bound on `taylor2TwoVarJacobian α g Δt ε u v`:
under bounds `|g|, |∂_u g|, |∂_v g|, |∂_{uu} g|, |∂_{uv} g|, |∂_{vv} g| ≤ B` at `(u, v)`,
whenever `0 < ε ≤ 1` and `ε ≤ Δt`, `‖F'‖₁ ≤ C · (Δt² / ε²)`. -/
theorem maxColL1Norm_taylor2TwoVarJacobian_le_uniform
    {α Δt ε u v B : ℝ} {g : ℝ × ℝ → ℝ}
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hε_le_dt : ε ≤ Δt) (hB : 0 ≤ B)
    (hg : |g (u, v)| ≤ B) (hgu : |partialU g (u, v)| ≤ B) (hgv : |partialV g (u, v)| ≤ B)
    (hguu : |partialUU g (u, v)| ≤ B) (hguv : |partialUV g (u, v)| ≤ B)
    (hgvv : |partialVV g (u, v)| ≤ B) :
    Matrix.maxColL1Norm (taylor2TwoVarJacobian α g Δt ε u v) ≤
      (2 + (3 / 2 : ℝ) * |α| + 2 * B +
        (1 / 2 : ℝ) * (B * |v| + |α| * B * |u| + |α| * B) + B ^ 2) * (Δt ^ 2 / ε ^ 2) :=
  maxColL1Norm_taylor2TwoVarJacobian_le_abs hε_pos hε_le_one
    (hε_le_dt.trans (le_abs_self Δt)) hB hg hgu hgv hguu hguv hgvv

/-- Fixed-step asymptotic induced `ℓ¹`-norm bound: for any `Δt ≠ 0`,
`‖taylor2TwoVarJacobian α g Δt ε u v‖₁ = O(Δt² / ε²)` as `ε → 0⁺`, unconditionally. -/
theorem maxColL1Norm_taylor2TwoVarJacobian_isBigO (α : ℝ) (g : ℝ × ℝ → ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (u v : ℝ) :
    (fun ε : ℝ ↦ Matrix.maxColL1Norm (taylor2TwoVarJacobian α g Δt ε u v))
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ Δt ^ 2 / ε ^ 2 := by
  let B : ℝ := max (max |g (u, v)| |partialU g (u, v)|)
    (max (max |partialV g (u, v)| |partialUU g (u, v)|)
      (max |partialUV g (u, v)| |partialVV g (u, v)|))
  refine isBigO_iff.mpr ⟨2 + (3 / 2 : ℝ) * |α| + 2 * B +
    (1 / 2 : ℝ) * (B * |v| + |α| * B * |u| + |α| * B) + B ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (abs_pos.mpr hΔt))] with ε hε
  rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.maxColL1Norm_nonneg _), Real.norm_eq_abs,
    abs_of_pos (div_pos (sq_pos_of_ne_zero hΔt) (sq_pos_of_pos hε.1))]
  exact maxColL1Norm_taylor2TwoVarJacobian_le_abs hε.1 (hε.2.le.trans (min_le_left _ _))
    (hε.2.le.trans (min_le_right _ _))
    (le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma cond_bound_of_norm_det {J : Matrix (Fin 2) (Fin 2) ℝ} {N D : ℝ}
    (hD_pos : 0 < D) (hN : Matrix.maxColL1Norm J ≤ N) (hD : D ≤ |J.det|) :
    J.l1CondNumber ≤ 2 * N ^ 2 / D := by
  rw [l1CondNumber_eq_mul_adjugate_div_abs_det (abs_pos.mp (lt_of_lt_of_le hD_pos hD))]
  have h1 := mul_le_mul_of_nonneg_left (maxColL1Norm_adjugate_finTwo_le J)
    (Matrix.maxColL1Norm_nonneg J)
  have h2 := pow_le_pow_left₀ (Matrix.maxColL1Norm_nonneg J) hN 2
  exact div_le_div₀ (by positivity) (by nlinarith) hD_pos hD

/-- Pointwise `O(ε⁻¹)` condition-number bound: for fixed `(α, Δt, u, v)` with `Δt ≠ 0` and
non-vanishing leading determinant coefficient `twoVarDetFactor g u v * g (u, v) ≠ 0`,
`cond₁(taylor2TwoVarJacobian α g Δt ε u v) = O(ε⁻¹)` as `ε → 0⁺`. -/
theorem l1CondNumber_taylor2TwoVarJacobian_isBigO (α : ℝ) (g : ℝ × ℝ → ℝ)
    {Δt u v : ℝ} (hΔt : Δt ≠ 0) (hlead : twoVarDetFactor g u v * g (u, v) ≠ 0) :
    (fun ε : ℝ ↦ (taylor2TwoVarJacobian α g Δt ε u v).l1CondNumber)
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ := by
  obtain ⟨CN, hCN_ev⟩ := isBigO_iff.mp (maxColL1Norm_taylor2TwoVarJacobian_isBigO α g hΔt u v)
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (h : 0 < _) ↦ h.ne'
  obtain ⟨CR, hCR_ev⟩ := isBigO_iff.mp
    ((det_taylor2TwoVarJacobian_sub_leading_isBigO α g Δt u v).mono (nhdsWithin_mono 0 hsub))
  set L : ℝ := (1 / 4 : ℝ) * Δt ^ 4 * |twoVarDetFactor g u v * g (u, v)|
  have hdt4_pos : 0 < Δt ^ 4 := by
    rw [show Δt ^ 4 = (Δt ^ 2) ^ 2 by ring]; exact sq_pos_of_pos (sq_pos_of_ne_zero hΔt)
  have hL_pos : 0 < L := mul_pos (mul_pos (by norm_num) hdt4_pos) (abs_pos.mpr hlead)
  set Rb : ℝ := max CR 0
  set Cf : ℝ := 2 * (max CN 0) ^ 2 * Δt ^ 4 / (L / 2)
  refine isBigO_iff.mpr ⟨Cf, ?_⟩
  filter_upwards [hCN_ev, hCR_ev, Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity :
    0 < L / (2 * (1 + Rb))))] with ε hCN hCR hε
  have hε_pos : 0 < ε := hε.1
  have h1_plus_R : (1 + Rb) * ε ≤ L / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + Rb))).mp
      (hε.2.trans_le (min_le_right _ _))
    linarith
  set J := taylor2TwoVarJacobian α g Δt ε u v
  set lead := (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v)
  have hrem_bd : |J.det - (1 + lead)| ≤ Rb * ε⁻¹ ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε_pos] at hCR
    exact hCR.trans (mul_le_mul_of_nonneg_right (le_max_left CR 0) (by positivity))
  have hlead_abs : |lead| = L / ε ^ 3 := by
    rw [show lead = ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) * (twoVarDetFactor g u v * g (u, v)) by
      dsimp [lead]; ring, abs_mul, abs_of_nonneg (by positivity)]; dsimp [L]; ring
  have hdet_lb : L / (2 * ε ^ 3) ≤ |J.det| := by
    have hsub' := abs_sub_abs_le_abs_sub lead J.det; rw [abs_sub_comm] at hsub'
    have htri : |J.det - lead| ≤ 1 + |J.det - (1 + lead)| := by
      rw [show J.det - lead = 1 + (J.det - (1 + lead)) by ring]
      exact (abs_add_le 1 (J.det - (1 + lead))).trans (by rw [abs_one])
    have h1_le_inv2 : 1 ≤ ε⁻¹ ^ 2 := by
      have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr (hε.2.le.trans (min_le_left _ _)); nlinarith
    have herr_le : 1 + Rb * ε⁻¹ ^ 2 ≤ L / (2 * ε ^ 3) := by
      have h1 : 1 + Rb * ε⁻¹ ^ 2 ≤ (1 + Rb) * ε⁻¹ ^ 2 := by nlinarith
      rw [show (1 + Rb) * ε⁻¹ ^ 2 = ((1 + Rb) * ε) / ε ^ 3 by field_simp [hε_pos.ne']] at h1
      exact h1.trans ((div_le_div_of_nonneg_right h1_plus_R (by positivity)).trans_eq (by ring))
    have hhalf : L / ε ^ 3 - L / (2 * ε ^ 3) = L / (2 * ε ^ 3) := by ring
    linarith
  have hN_bd : Matrix.maxColL1Norm J ≤ max CN 0 * (Δt ^ 2 / ε ^ 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.maxColL1Norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (div_pos (sq_pos_of_ne_zero hΔt) (sq_pos_of_pos hε_pos))] at hCN
    exact hCN.trans (mul_le_mul_of_nonneg_right (le_max_left CN 0) (by positivity))
  rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.l1CondNumber_nonneg _), Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε_pos)]
  refine (cond_bound_of_norm_det (by positivity) hN_bd hdet_lb).trans_eq ?_
  dsimp [Cf]; field_simp [hε_pos.ne', hL_pos.ne']

/-- Uniform-regime `O(ε⁻¹)` condition-number bound: for fixed bounds `0 < Δt₀ ≤ Δt ≤ Δt₁`,
`|u|, |v| ≤ R`, `g` and its partials up to order 2 bounded by `B`, and
`|twoVarDetFactor g u v * g (u, v)| ≥ c > 0`, there exist uniform constants `ε₀ > 0` and `C > 0`
such that `cond₁(taylor2TwoVarJacobian α g Δt ε u v) ≤ C · ε⁻¹` for all `0 < ε ≤ ε₀`. -/
theorem l1CondNumber_taylor2TwoVarJacobian_uniform
    (α Δt₀ Δt₁ R B c : ℝ) (hΔt₀ : 0 < Δt₀) (hΔt : Δt₀ ≤ Δt₁)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ (g : ℝ × ℝ → ℝ) (Δt u v ε : ℝ),
      Δt₀ ≤ Δt → Δt ≤ Δt₁ → |u| ≤ R → |v| ≤ R →
      |g (u, v)| ≤ B → |partialU g (u, v)| ≤ B → |partialV g (u, v)| ≤ B →
      |partialUU g (u, v)| ≤ B → |partialUV g (u, v)| ≤ B → |partialVV g (u, v)| ≤ B →
      c ≤ |twoVarDetFactor g u v * g (u, v)| →
      0 < ε → ε ≤ ε₀ →
      (taylor2TwoVarJacobian α g Δt ε u v).l1CondNumber ≤ C * ε⁻¹ := by
  let CN : ℝ := 2 + (3 / 2 : ℝ) * |α| + 2 * B +
    (1 / 2 : ℝ) * (B * R + |α| * B * R + |α| * B) + B ^ 2
  have hΔt₁_pos : 0 < Δt₁ := lt_of_lt_of_le hΔt₀ hΔt
  let L0 : ℝ := (1 / 4 : ℝ) * Δt₀ ^ 4 * c
  let Ksum : ℝ := detRemBound α Δt₁ R B
  have hKsum_pos : 0 < Ksum := detRemBound_pos α Δt₁ R B
  have hL0_pos : 0 < L0 := by positivity
  let ε₀ : ℝ := min (min 1 Δt₀) (L0 / (2 * Ksum))
  let C : ℝ := 2 * CN ^ 2 * Δt₁ ^ 4 / (L0 / 2)
  refine ⟨ε₀, lt_min (lt_min zero_lt_one hΔt₀) (by positivity), C, by positivity,
    fun g Δt u v ε hΔt_lo hΔt_hi hu hv hg hgu hgv hguu hguv hgvv hc_lb hε_pos hε_le ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_dt : ε ≤ Δt :=
    hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans hΔt_lo)
  have hΔt_pos : 0 < Δt := lt_of_lt_of_le hΔt₀ hΔt_lo
  have hΔt_abs : |Δt| ≤ Δt₁ := by rwa [abs_of_pos hΔt_pos]
  set J := taylor2TwoVarJacobian α g Δt ε u v
  have hnorm_bd : Matrix.maxColL1Norm J ≤ CN * (Δt₁ ^ 2 / ε ^ 2) := by
    have hbase := maxColL1Norm_taylor2TwoVarJacobian_le_uniform (α := α)
      hε_pos hε_le1 hε_le_dt hB hg hgu hgv hguu hguv hgvv
    have hC_le : 2 + (3 / 2 : ℝ) * |α| + 2 * B +
        (1 / 2 : ℝ) * (B * |v| + |α| * B * |u| + |α| * B) + B ^ 2 ≤ CN := by
      dsimp [CN]; gcongr
    exact (hbase.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))).trans (by gcongr)
  have hdet_lb : L0 / (2 * ε ^ 3) ≤ |J.det| := by
    set lead := (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor g u v * g (u, v)
    have hlead_lb : L0 / ε ^ 3 ≤ |lead| := by
      rw [show lead = ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) * (twoVarDetFactor g u v * g (u, v)) by
        dsimp [lead]; ring, abs_mul, abs_of_nonneg (by positivity)]
      dsimp [L0]
      calc (1 / 4 : ℝ) * Δt₀ ^ 4 * c / ε ^ 3 = ((1 / 4 : ℝ) * Δt₀ ^ 4 / ε ^ 3) * c := by ring
        _ ≤ ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) * |twoVarDetFactor g u v * g (u, v)| := by gcongr
    have hrem_le : |J.det - lead| ≤ Ksum * ε⁻¹ ^ 2 :=
      abs_det_sub_leading_le hΔt_abs hu hv hg hgu hgv hguu hguv hgvv hε_pos hε_le1
    have hK_eps : Ksum * ε⁻¹ ^ 2 ≤ L0 / (2 * ε ^ 3) := by
      have h1 : Ksum * ε ≤ L0 / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ksum)).mp
          (hε_le.trans (min_le_right _ _))
        linarith
      rw [show Ksum * ε⁻¹ ^ 2 = (Ksum * ε) / ε ^ 3 by field_simp [hε_pos.ne']]
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
    have hrev := abs_sub_abs_le_abs_sub lead J.det; rw [abs_sub_comm] at hrev
    have hhalf : L0 / ε ^ 3 - L0 / (2 * ε ^ 3) = L0 / (2 * ε ^ 3) := by ring
    linarith
  refine (cond_bound_of_norm_det (by positivity) hnorm_bd hdet_lb).trans_eq ?_
  dsimp [C]; field_simp [hε_pos.ne', hL0_pos.ne']

/-- For `ContDiff ℝ 3 g`, the Fréchet derivative matrix of
`y ↦ taylor2TwoVarSystem α g Δt ε (y 0) (y 1)` at `![u, v]` in standard basis directions equals
`taylor2TwoVarJacobian α g Δt ε u v`. -/
theorem fderivMatrix_taylor2TwoVarSystem_eq_jacobian {α : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (Δt ε u v : ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ taylor2TwoVarSystem α g Δt ε (y 0) (y 1))
        ![u, v] (Pi.single j (1 : ℝ)) i) =
      taylor2TwoVarJacobian α g Δt ε u v := by
  ext i j
  rw [Matrix.of_apply, fderiv_taylor2TwoVarSystem_eq_jacobian hg Δt ε u v, Matrix.mulVec_single]
  simp

/-! ### 2. Smooth Uniformly Bounded Counterexample (`g(u, v) = sin v`) -/

/-- Globally smooth, uniformly bounded stiff term `g(u, v) = sin v` for which `Dg = 0` and
`cond₁(F') = Θ(ε⁻²)` (rather than `O(ε⁻¹)`) at `α = 0, Δt = 1, (u, v) = (0, π / 6)`. -/
noncomputable def counterexampleSinStiff (p : ℝ × ℝ) : ℝ := Real.sin p.2

/-- Definitional unfolding of `counterexampleSinStiff`. -/
theorem counterexampleSinStiff_def (p : ℝ × ℝ) : counterexampleSinStiff p = Real.sin p.2 := rfl

/-- `counterexampleSinStiff` is `C^∞` on all of `ℝ × ℝ`. -/
theorem contDiff_counterexampleSinStiff : ContDiff ℝ ∞ counterexampleSinStiff :=
  Real.contDiff_sin.comp contDiff_snd

/-- Every Fréchet derivative of `counterexampleSinStiff` of arbitrary order `m : ℕ` (including
all partial derivatives of orders 0, 1, 2, 3, and higher) is globally bounded by `1` on `ℝ × ℝ`. -/
theorem norm_iteratedFDeriv_counterexampleSinStiff_le (m : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ m counterexampleSinStiff p‖ ≤ 1 := by
  have heq : counterexampleSinStiff = Real.sin ∘ ContinuousLinearMap.snd ℝ ℝ ℝ := rfl
  rw [heq, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (Real.contDiff_sin (n := m)) p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousLinearMap.norm_snd, Finset.prod_const_one, mul_one,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one m p.2

private lemma partialU_counterexampleSinStiff (p : ℝ × ℝ) :
    partialU counterexampleSinStiff p = 0 := by
  change deriv (fun x ↦ Real.sin p.2) p.1 = 0
  exact deriv_const p.1 (Real.sin p.2)

private lemma partialV_counterexampleSinStiff (p : ℝ × ℝ) :
    partialV counterexampleSinStiff p = Real.cos p.2 := by
  change deriv Real.sin p.2 = Real.cos p.2
  rw [Real.deriv_sin]

private lemma partialUU_counterexampleSinStiff (p : ℝ × ℝ) :
    partialUU counterexampleSinStiff p = 0 := by
  change deriv (fun x ↦ partialU counterexampleSinStiff (x, p.2)) p.1 = 0
  simp [partialU_counterexampleSinStiff]

private lemma partialUV_counterexampleSinStiff (p : ℝ × ℝ) :
    partialUV counterexampleSinStiff p = 0 := by
  change deriv (fun x ↦ partialV counterexampleSinStiff (x, p.2)) p.1 = 0
  simp [partialV_counterexampleSinStiff]

private lemma partialVV_counterexampleSinStiff (p : ℝ × ℝ) :
    partialVV counterexampleSinStiff p = -Real.sin p.2 := by
  change deriv (fun y ↦ partialV counterexampleSinStiff (p.1, y)) p.2 = -Real.sin p.2
  rw [show (fun y : ℝ ↦ partialV counterexampleSinStiff (p.1, y)) = Real.cos from
    funext fun y ↦ partialV_counterexampleSinStiff (p.1, y), Real.deriv_cos]

/-- `counterexampleSinStiff` and all of its coordinate partial derivatives up to order 2 are
globally bounded by `1` on all of `ℝ × ℝ`. -/
theorem counterexampleSinStiff_partials_bounded (p : ℝ × ℝ) :
    |counterexampleSinStiff p| ≤ 1 ∧ |partialU counterexampleSinStiff p| ≤ 1 ∧
      |partialV counterexampleSinStiff p| ≤ 1 ∧ |partialUU counterexampleSinStiff p| ≤ 1 ∧
      |partialUV counterexampleSinStiff p| ≤ 1 ∧ |partialVV counterexampleSinStiff p| ≤ 1 := by
  refine ⟨Real.abs_sin_le_one p.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialU_counterexampleSinStiff, abs_zero]; norm_num
  · rw [partialV_counterexampleSinStiff]; exact Real.abs_cos_le_one p.2
  · rw [partialUU_counterexampleSinStiff, abs_zero]; norm_num
  · rw [partialUV_counterexampleSinStiff, abs_zero]; norm_num
  · rw [partialVV_counterexampleSinStiff, abs_neg]; exact Real.abs_sin_le_one p.2

/-- Exact determinant of `taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (π / 6)` for
`ε ≠ 0`: `det(F') = 1 - √3 / (2 ε) + 1 / (4 ε²)`. -/
theorem det_taylor2TwoVarJacobian_counterexampleSinStiff {ε : ℝ} (hε : ε ≠ 0) :
    (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).det =
      1 - Real.sqrt 3 / (2 * ε) + 1 / (4 * ε ^ 2) := by
  rw [Matrix.det_fin_two, taylor2TwoVarJacobian_00, taylor2TwoVarJacobian_01,
    taylor2TwoVarJacobian_10, taylor2TwoVarJacobian_11]
  simp only [counterexampleSinStiff_def, partialU_counterexampleSinStiff,
    partialV_counterexampleSinStiff, partialUU_counterexampleSinStiff,
    partialUV_counterexampleSinStiff, partialVV_counterexampleSinStiff, Real.sin_pi_div_six,
    Real.cos_pi_div_six]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hε]; ring_nf; rw [hsq]; ring

private lemma counterexampleSinStiff_det_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).det := by
  rw [det_taylor2TwoVarJacobian_counterexampleSinStiff hε.ne']
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (1 - Real.sqrt 3 / (4 * ε)) ^ 2 + 1 / (16 * ε ^ 2) := by positivity
  have heq : 1 - Real.sqrt 3 / (2 * ε) + 1 / (4 * ε ^ 2) =
      (1 - Real.sqrt 3 / (4 * ε)) ^ 2 + 1 / (16 * ε ^ 2) := by
    field_simp [hε.ne']; ring_nf; rw [hsq]; ring
  linarith

/-- For every `ε > 0`, `taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (π / 6)` is
invertible. -/
theorem isUnit_taylor2TwoVarJacobian_counterexampleSinStiff {ε : ℝ} (hε : 0 < ε) :
    IsUnit (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (counterexampleSinStiff_det_pos hε).ne')

/-- Explicit quadratic lower bound on the `ℓ¹` condition number of `counterexampleSinStiff` at
`α = 0, Δt = 1, (u, v) = (0, π / 6)` for all `ε > 0`:
`1 / (4 ε²) - √3 / (2 ε) ≤ cond₁(F')`. -/
theorem l1CondNumber_counterexampleSinStiff_lower_bound {ε : ℝ} (hε : 0 < ε) :
    1 / (4 * ε ^ 2) - Real.sqrt 3 / (2 * ε) ≤
      (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).l1CondNumber := by
  set J := taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)
  have hdet_eq : J.det = 1 - Real.sqrt 3 / (2 * ε) + 1 / (4 * ε ^ 2) :=
    det_taylor2TwoVarJacobian_counterexampleSinStiff hε.ne'
  have hdet_pos : 0 < J.det := counterexampleSinStiff_det_pos hε
  have hJ11 : J 1 1 = J.det := by
    rw [hdet_eq]; dsimp [J]; rw [taylor2TwoVarJacobian_11]
    simp only [counterexampleSinStiff_def, partialU_counterexampleSinStiff,
      partialV_counterexampleSinStiff, partialUV_counterexampleSinStiff,
      partialVV_counterexampleSinStiff, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hε.ne']; ring_nf; rw [hsq]; ring
  have hJ10 : J 1 0 = 0 := by
    dsimp [J]; rw [taylor2TwoVarJacobian_10]
    simp [partialU_counterexampleSinStiff, partialUU_counterexampleSinStiff,
      partialUV_counterexampleSinStiff]
  have hnorm_lb : J.det ≤ Matrix.maxColL1Norm J := by
    rw [maxColL1Norm_finTwo]; refine le_trans ?_ (le_max_right _ _)
    rw [hJ11, abs_of_pos hdet_pos]; linarith [abs_nonneg (J 0 1)]
  have hadj_lb : J.det ≤ Matrix.maxColL1Norm J.adjugate := by
    rw [maxColL1Norm_finTwo]
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_neg, hJ10, abs_zero, add_zero, hJ11, abs_of_pos hdet_pos]
    exact le_max_left _ _
  rw [l1CondNumber_eq_mul_adjugate_div_abs_det hdet_pos.ne', abs_of_pos hdet_pos]
  have hdiv := div_le_div_of_nonneg_right
    (mul_le_mul hnorm_lb hadj_lb hdet_pos.le (Matrix.maxColL1Norm_nonneg _)) hdet_pos.le
  rw [mul_div_cancel_right₀ _ hdet_pos.ne'] at hdiv; linarith

/-- Exact asymptotic growth `cond₁(F') = Θ(ε⁻²)` as `ε → 0⁺` for `counterexampleSinStiff` at
`α = 0, Δt = 1, (u, v) = (0, π / 6)`. -/
theorem l1CondNumber_counterexampleSinStiff_isTheta :
    (fun ε : ℝ ↦
      (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).l1CondNumber)
      =Θ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor
  · refine isBigO_iff.mpr ⟨8, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hε
    have hε_pos : 0 < ε := hε.1
    set J := taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)
    have hdet_eq : J.det = 1 - Real.sqrt 3 / (2 * ε) + 1 / (4 * ε ^ 2) :=
      det_taylor2TwoVarJacobian_counterexampleSinStiff hε_pos.ne'
    have hdet_pos : 0 < J.det := counterexampleSinStiff_det_pos hε_pos
    have hJ00 : J 0 0 = 1 := by
      dsimp [J]; rw [taylor2TwoVarJacobian_00]; simp [partialU_counterexampleSinStiff]
    have hJ10 : J 1 0 = 0 := by
      dsimp [J]; rw [taylor2TwoVarJacobian_10]
      simp [partialU_counterexampleSinStiff, partialUU_counterexampleSinStiff,
        partialUV_counterexampleSinStiff]
    have hJ11 : J 1 1 = J.det := by
      rw [hdet_eq]; dsimp [J]; rw [taylor2TwoVarJacobian_11]
      simp only [counterexampleSinStiff_def, partialU_counterexampleSinStiff,
        partialV_counterexampleSinStiff, partialUV_counterexampleSinStiff,
        partialVV_counterexampleSinStiff, Real.sin_pi_div_six, Real.cos_pi_div_six]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hε_pos.ne']; ring_nf; rw [hsq]; ring
    have hJ01 : J 0 1 = -1 + Real.sqrt 3 / (4 * ε) := by
      dsimp [J]; rw [taylor2TwoVarJacobian_01]
      simp [partialV_counterexampleSinStiff, Real.cos_pi_div_six]; ring
    have hinv_le : 1 / ε ≤ 1 / (16 * ε ^ 2) := by
      rw [div_le_div_iff₀ hε_pos (by positivity)]; nlinarith [hε.2]
    have hq1 : 1 / (4 * ε ^ 2) = 4 * (1 / (16 * ε ^ 2)) := by ring
    have hq2 : 1 / (8 * ε ^ 2) = 2 * (1 / (16 * ε ^ 2)) := by ring
    have hdet_ge : 1 / (8 * ε ^ 2) ≤ J.det := by
      have h1 : Real.sqrt 3 / (2 * ε) ≤ 1 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε_pos]; nlinarith
      linarith
    have h1_le_det : 1 ≤ J.det := by
      have : 1 ≤ 1 / (8 * ε ^ 2) := (one_le_div (by positivity)).mpr (by nlinarith [hε.2])
      linarith
    have hJ01_le : |J 0 1| ≤ J.det := by
      rw [hJ01]
      have h1 : |-1 + Real.sqrt 3 / (4 * ε)| ≤ 1 + Real.sqrt 3 / (4 * ε) := by
        refine (abs_add_le (-1) (Real.sqrt 3 / (4 * ε))).trans ?_
        rw [abs_neg, abs_one, abs_of_nonneg (by positivity)]
      have h2 : Real.sqrt 3 / (4 * ε) ≤ 1 / (2 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h3 : 1 ≤ 1 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith [hε.2])
      have h4 : 1 / (2 * ε) + 1 / (2 * ε) = 1 / ε := by ring
      linarith
    have hnorm_le : Matrix.maxColL1Norm J ≤ 2 * J.det := by
      rw [maxColL1Norm_finTwo, hJ00, hJ10, hJ11, abs_one, abs_zero, add_zero, abs_of_pos hdet_pos]
      exact max_le (by linarith) (by linarith)
    have hadj_le : Matrix.maxColL1Norm J.adjugate ≤ 2 * J.det := by
      rw [maxColL1Norm_finTwo]
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg, hJ00, hJ10, hJ11, abs_one,
        abs_zero, add_zero, abs_of_pos hdet_pos]
      exact max_le (by linarith) (by linarith)
    have hdet_ub : J.det ≤ 2 * ε⁻¹ ^ 2 := by
      have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr (by linarith [hε.2]); nlinarith
      have h2 : 0 ≤ Real.sqrt 3 / (2 * ε) := by positivity
      have h3 : 1 / (4 * ε ^ 2) = (1 / 4) * ε⁻¹ ^ 2 := by field_simp [hε_pos.ne']
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.l1CondNumber_nonneg _), Real.norm_eq_abs,
      abs_pow, abs_inv, abs_of_pos hε_pos,
      l1CondNumber_eq_mul_adjugate_div_abs_det hdet_pos.ne', abs_of_pos hdet_pos]
    have hmul := mul_le_mul hnorm_le hadj_le (Matrix.maxColL1Norm_nonneg _) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul hdet_pos.le
    rw [show 2 * J.det * (2 * J.det) / J.det = 4 * J.det by
      field_simp [hdet_pos.ne']; ring] at hdiv
    linarith
  · refine isBigO_iff.mpr ⟨8, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hlb := l1CondNumber_counterexampleSinStiff_lower_bound hε_pos
    have h1 : Real.sqrt 3 / (2 * ε) ≤ 1 / (8 * ε ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hε.2]
    have hq : 1 / (4 * ε ^ 2) = 2 * (1 / (8 * ε ^ 2)) := by ring
    rw [Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε_pos, Real.norm_eq_abs,
      abs_of_nonneg (Matrix.l1CondNumber_nonneg _)]
    have h2 : 1 / (8 * ε ^ 2) ≤ (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0
        (Real.pi / 6)).l1CondNumber := by linarith
    have h3 : 8 * (1 / (8 * ε ^ 2)) = ε⁻¹ ^ 2 := by field_simp [hε_pos.ne']
    linarith

/-- On the globally smooth, uniformly bounded stiff term `counterexampleSinStiff`
(`g(u, v) = sin v`) at `α = 0, Δt = 1, (u, v) = (0, π / 6)`, the Jacobian `F'` is nonsingular for
every `ε > 0`, yet `cond₁(F')` is not `O(ε⁻¹)` as `ε → 0⁺`. -/
theorem not_l1CondNumber_counterexampleSinStiff_isBigO_inv :
    ¬ ((fun ε : ℝ ↦
        (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).l1CondNumber)
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹) := by
  intro hO
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp
    (l1CondNumber_counterexampleSinStiff_isTheta.symm.isBigO.trans hO)
  let ε₁ : ℝ := 1 / (max C 0 + 1)
  have hε₁_pos : 0 < ε₁ := div_pos zero_lt_one (by positivity)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε⁻¹ ^ 2 ≤ max C 0 * ε⁻¹ ∧ 0 < ε ∧ ε < ε₁ := by
    filter_upwards [hC_ev, Ioo_mem_nhdsGT hε₁_pos] with ε hC hε
    rw [Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε.1, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε.1)] at hC
    exact ⟨hC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_pos.mpr hε.1).le),
      hε.1, hε.2⟩
  obtain ⟨ε, hbd, hε_pos, hε_lt⟩ := hev.exists
  have h1 : 1 ≤ max C 0 * ε := by
    have := mul_le_mul_of_nonneg_right hbd (sq_pos_of_pos hε_pos).le
    have hl : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp [hε_pos.ne']
    have hr : max C 0 * ε⁻¹ * ε ^ 2 = max C 0 * ε := by field_simp [hε_pos.ne']
    linarith
  have h2 : (max C 0 + 1) * ε < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < max C 0 + 1)).mp hε_lt; linarith
  linarith

/-- End-to-end smooth uniformly bounded counterexample on the actual Fréchet Jacobian matrix of
`taylor2TwoVarSystem 0 counterexampleSinStiff 1 ε` at `(0, π / 6)`: `counterexampleSinStiff` is
`C^∞` with all iterated Fréchet derivatives bounded by `1`, its Fréchet Jacobian is invertible
for every `ε > 0`, and yet its `ℓ¹` condition number is not `O(ε⁻¹)` as `ε → 0⁺`. -/
theorem proposition3_counterexample_fderiv :
    ContDiff ℝ ∞ counterexampleSinStiff ∧
      (∀ m : ℕ, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ m counterexampleSinStiff p‖ ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε →
        IsUnit (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fun y : Fin 2 → ℝ ↦
            taylor2TwoVarSystem 0 counterexampleSinStiff 1 ε (y 0) (y 1))
            ![0, Real.pi / 6] (Pi.single j (1 : ℝ)) i)) ∧
      ¬ ((fun ε : ℝ ↦
          (Matrix.of fun i j : Fin 2 ↦
            fderiv ℝ (fun y : Fin 2 → ℝ ↦
              taylor2TwoVarSystem 0 counterexampleSinStiff 1 ε (y 0) (y 1))
              ![0, Real.pi / 6] (Pi.single j (1 : ℝ)) i).l1CondNumber)
        =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹) := by
  have hg3 : ContDiff ℝ 3 counterexampleSinStiff := Real.contDiff_sin.comp contDiff_snd
  have hJ : ∀ ε : ℝ,
      (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fun y : Fin 2 → ℝ ↦
          taylor2TwoVarSystem 0 counterexampleSinStiff 1 ε (y 0) (y 1))
          ![0, Real.pi / 6] (Pi.single j (1 : ℝ)) i) =
        taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6) :=
    fun ε ↦ fderivMatrix_taylor2TwoVarSystem_eq_jacobian hg3 1 ε 0 (Real.pi / 6)
  have hfun :
      (fun ε : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fun y : Fin 2 → ℝ ↦
            taylor2TwoVarSystem 0 counterexampleSinStiff 1 ε (y 0) (y 1))
            ![0, Real.pi / 6] (Pi.single j (1 : ℝ)) i).l1CondNumber) =
        fun ε : ℝ ↦
          (taylor2TwoVarJacobian 0 counterexampleSinStiff 1 ε 0 (Real.pi / 6)).l1CondNumber :=
    funext fun ε ↦ congrArg Matrix.l1CondNumber (hJ ε)
  refine ⟨contDiff_counterexampleSinStiff, norm_iteratedFDeriv_counterexampleSinStiff_le,
    fun ε hε ↦ ?_, ?_⟩
  · rw [hJ ε]
    exact isUnit_taylor2TwoVarJacobian_counterexampleSinStiff hε
  · rw [hfun]
    exact not_l1CondNumber_counterexampleSinStiff_isBigO_inv

/-! ### 3. Remark 6 (Part 2): Pareschi–Russo and van der Pol Analytical Identities -/

/-- Stiff term `g(u, v) = sin u - v` of the Pareschi–Russo problem. -/
noncomputable def prStiffTerm (p : ℝ × ℝ) : ℝ := Real.sin p.1 - p.2

/-- Definitional unfolding of `prStiffTerm`. -/
theorem prStiffTerm_def (p : ℝ × ℝ) : prStiffTerm p = Real.sin p.1 - p.2 := rfl

private lemma partialV_prStiffTerm (p : ℝ × ℝ) : partialV prStiffTerm p = -1 := by
  change deriv (fun y : ℝ ↦ Real.sin p.1 - y) p.2 = -1
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin p.1 - y) (0 - 1) p.2 :=
    (hasDerivAt_const p.2 (Real.sin p.1)).sub (hasDerivAt_id p.2)
  rw [hd.deriv]; norm_num

/-- For the Pareschi–Russo stiff term `g(u, v) = sin u - v`, the differential determinant factor
`Dg(u, v)` vanishes identically. -/
theorem twoVarDetFactor_prStiffTerm (u v : ℝ) : twoVarDetFactor prStiffTerm u v = 0 := by
  have huv : partialUV prStiffTerm (u, v) = 0 := by
    change deriv (fun x ↦ partialV prStiffTerm (x, v)) u = 0; simp [partialV_prStiffTerm]
  have hvv : partialVV prStiffTerm (u, v) = 0 := by
    change deriv (fun y ↦ partialV prStiffTerm (u, y)) v = 0; simp [partialV_prStiffTerm]
  simp [twoVarDetFactor_def, huv, hvv]

/-- Because `twoVarDetFactor prStiffTerm u v = 0`, the determinant of the Pareschi–Russo Taylor-2
Newton Jacobian satisfies `det(F') = O(ε⁻²)` as `ε → 0⁺`. -/
theorem det_taylor2TwoVarJacobian_prStiffTerm_isBigO (α Δt u v : ℝ) :
    (fun ε : ℝ ↦ (taylor2TwoVarJacobian α prStiffTerm Δt ε u v).det)
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (h : 0 < _) ↦ h.ne'
  have hrem : (fun ε : ℝ ↦ (taylor2TwoVarJacobian α prStiffTerm Δt ε u v).det - 1)
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
    simpa [twoVarDetFactor_prStiffTerm] using
      (det_taylor2TwoVarJacobian_sub_leading_isBigO α prStiffTerm Δt u v).mono
        (nhdsWithin_mono 0 hsub)
  have hone : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [norm_one, one_mul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε.1]
    have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le; nlinarith
  simpa using hrem.add hone

/-- Stiff term `g(y₁, y₂) = (1 - y₁²) y₂ - y₁` of the van der Pol problem. -/
def vdpStiffTerm (p : ℝ × ℝ) : ℝ := (1 - p.1 ^ 2) * p.2 - p.1

/-- Definitional unfolding of `vdpStiffTerm`. -/
theorem vdpStiffTerm_def (p : ℝ × ℝ) : vdpStiffTerm p = (1 - p.1 ^ 2) * p.2 - p.1 := rfl

private lemma partialU_vdpStiffTerm (p : ℝ × ℝ) :
    partialU vdpStiffTerm p = -2 * p.1 * p.2 - 1 := by
  change deriv (fun x : ℝ ↦ (1 - x ^ 2) * p.2 - x) p.1 = -2 * p.1 * p.2 - 1
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * p.2 - x)
      ((0 - 2 * p.1 ^ (2 - 1)) * p.2 - 1) p.1 :=
    (((hasDerivAt_const p.1 (1 : ℝ)).sub (hasDerivAt_pow 2 p.1)).mul_const p.2).sub
      (hasDerivAt_id p.1)
  rw [hd.deriv]; ring

private lemma partialV_vdpStiffTerm (p : ℝ × ℝ) :
    partialV vdpStiffTerm p = 1 - p.1 ^ 2 := by
  change deriv (fun y : ℝ ↦ (1 - p.1 ^ 2) * y - p.1) p.2 = 1 - p.1 ^ 2
  have hd : HasDerivAt (fun y : ℝ ↦ (1 - p.1 ^ 2) * y - p.1) ((1 - p.1 ^ 2) * 1 - 0) p.2 :=
    ((hasDerivAt_id p.2).const_mul (1 - p.1 ^ 2)).sub (hasDerivAt_const p.2 p.1)
  rw [hd.deriv]; ring

private lemma partialUU_vdpStiffTerm (p : ℝ × ℝ) : partialUU vdpStiffTerm p = -2 * p.2 := by
  change deriv (fun x ↦ partialU vdpStiffTerm (x, p.2)) p.1 = -2 * p.2
  rw [show (fun x : ℝ ↦ partialU vdpStiffTerm (x, p.2)) = fun x ↦ (-2 * p.2) * x - 1 by
    ext x; rw [partialU_vdpStiffTerm]; ring]
  have hd : HasDerivAt (fun x : ℝ ↦ (-2 * p.2) * x - 1) ((-2 * p.2) * 1 - 0) p.1 :=
    ((hasDerivAt_id p.1).const_mul (-2 * p.2)).sub (hasDerivAt_const p.1 (1 : ℝ))
  rw [hd.deriv]; ring

private lemma partialUV_vdpStiffTerm (p : ℝ × ℝ) : partialUV vdpStiffTerm p = -2 * p.1 := by
  change deriv (fun x ↦ partialV vdpStiffTerm (x, p.2)) p.1 = -2 * p.1
  rw [show (fun x : ℝ ↦ partialV vdpStiffTerm (x, p.2)) = fun x ↦ 1 - x ^ 2 from
    funext fun x ↦ partialV_vdpStiffTerm (x, p.2)]
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - 2 * p.1 ^ (2 - 1)) p.1 :=
    (hasDerivAt_const p.1 (1 : ℝ)).sub (hasDerivAt_pow 2 p.1)
  rw [hd.deriv]; ring

private lemma partialVV_vdpStiffTerm (p : ℝ × ℝ) : partialVV vdpStiffTerm p = 0 := by
  change deriv (fun y ↦ partialV vdpStiffTerm (p.1, y)) p.2 = 0
  rw [show (fun y : ℝ ↦ partialV vdpStiffTerm (p.1, y)) = fun _ ↦ 1 - p.1 ^ 2 from
    funext fun y ↦ partialV_vdpStiffTerm (p.1, y), deriv_const]

/-- For the van der Pol stiff term `g(y₁, y₂) = (1 - y₁²) y₂ - y₁`, the differential determinant
factor satisfies `Dg(y₁, y₂) = 2 y₁ (1 - y₁²)`. -/
theorem twoVarDetFactor_vdpStiffTerm (y₁ y₂ : ℝ) :
    twoVarDetFactor vdpStiffTerm y₁ y₂ = 2 * y₁ * (1 - y₁ ^ 2) := by
  rw [twoVarDetFactor_def, partialVV_vdpStiffTerm, partialV_vdpStiffTerm, partialUV_vdpStiffTerm]
  ring

/-- Concrete non-vacuity witness for `l1CondNumber_taylor2TwoVarJacobian_isBigO`:
`vdpStiffTerm` at `(2, 1)` with `α = 1, Δt = 1` satisfies `g(2, 1) = -5 ≠ 0` and
`Dg(2, 1) = -12 ≠ 0`, yielding `cond₁(F') = O(ε⁻¹)` as `ε → 0⁺`. -/
theorem vdpStiffTerm_prop3_nonvacuity_witness :
    vdpStiffTerm (2, 1) = -5 ∧ twoVarDetFactor vdpStiffTerm 2 1 = -12 ∧
      ((fun ε : ℝ ↦ (taylor2TwoVarJacobian 1 vdpStiffTerm 1 ε 2 1).l1CondNumber)
        =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹) := by
  have hg : vdpStiffTerm (2, 1) = -5 := by norm_num [vdpStiffTerm_def]
  have hdg : twoVarDetFactor vdpStiffTerm 2 1 = -12 := by
    rw [twoVarDetFactor_vdpStiffTerm]; norm_num
  refine ⟨hg, hdg, l1CondNumber_taylor2TwoVarJacobian_isBigO 1 vdpStiffTerm one_ne_zero ?_⟩
  rw [hg, hdg]; norm_num

private lemma contDiff_vdpStiffTerm : ContDiff ℝ ∞ vdpStiffTerm :=
  ((contDiff_const.sub (contDiff_fst.pow 2)).mul contDiff_snd).sub contDiff_fst

/-- End-to-end non-vacuity witness on the actual Fréchet Jacobian matrix of
`taylor2TwoVarSystem 1 vdpStiffTerm 1 ε` at `(2, 1)`: `vdpStiffTerm` is `C^∞` on `ℝ × ℝ`,
satisfies `g(2, 1) = -5 ≠ 0` and `Dg(2, 1) = -12 ≠ 0`, and its Fréchet Jacobian has `ℓ¹`
condition number `O(ε⁻¹)` as `ε → 0⁺`. -/
theorem vdpStiffTerm_prop3_fderiv_witness :
    ContDiff ℝ ∞ vdpStiffTerm ∧
      vdpStiffTerm (2, 1) = -5 ∧ twoVarDetFactor vdpStiffTerm 2 1 = -12 ∧
      ((fun ε : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fun y : Fin 2 → ℝ ↦
            taylor2TwoVarSystem 1 vdpStiffTerm 1 ε (y 0) (y 1))
            ![2, 1] (Pi.single j (1 : ℝ)) i).l1CondNumber)
        =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹) := by
  have hg3 : ContDiff ℝ 3 vdpStiffTerm :=
    ((contDiff_const.sub (contDiff_fst.pow 2)).mul contDiff_snd).sub contDiff_fst
  have hfun :
      (fun ε : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦
          fderiv ℝ (fun y : Fin 2 → ℝ ↦
            taylor2TwoVarSystem 1 vdpStiffTerm 1 ε (y 0) (y 1))
            ![2, 1] (Pi.single j (1 : ℝ)) i).l1CondNumber) =
        fun ε : ℝ ↦ (taylor2TwoVarJacobian 1 vdpStiffTerm 1 ε 2 1).l1CondNumber :=
    funext fun ε ↦
      congrArg Matrix.l1CondNumber (fderivMatrix_taylor2TwoVarSystem_eq_jacobian hg3 1 ε 2 1)
  rw [hfun]
  exact ⟨contDiff_vdpStiffTerm, vdpStiffTerm_prop3_nonvacuity_witness⟩

/-- Along any bounded trajectory `(u ε, v ε)` satisfying the well-preparedness condition
`vdpStiffTerm (u ε, v ε) = O(ε)` as `ε → 0⁺`, the determinant of the van der Pol Taylor-2 Newton
Jacobian satisfies `det(F') = O(ε⁻²)`. -/
theorem det_taylor2TwoVarJacobian_vdpStiffTerm_isBigO_of_wellPrepared
    (α Δt : ℝ) {u v : ℝ → ℝ}
    (hu : u =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ))
    (hv : v =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ))
    (hwp : (fun ε : ℝ ↦ vdpStiffTerm (u ε, v ε)) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε : ℝ ↦ (taylor2TwoVarJacobian α vdpStiffTerm Δt ε (u ε) (v ε)).det)
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
  obtain ⟨Ru, hRu_ev⟩ := isBigO_iff.mp hu
  obtain ⟨Rv, hRv_ev⟩ := isBigO_iff.mp hv
  obtain ⟨Cg, hCg_ev⟩ := isBigO_iff.mp hwp
  set R : ℝ := max (max Ru Rv) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Cg' : ℝ := max Cg 0
  set B : ℝ := max (Cg' + 1) (2 * R ^ 2 + 2 * R + 1)
  have hB_pos : 0 < B := by positivity
  set Klead : ℝ := (1 / 4 : ℝ) * Δt ^ 4 * (2 * R * (1 + R ^ 2)) * Cg'
  refine isBigO_iff.mpr ⟨detRemBound α |Δt| R B + Klead, ?_⟩
  filter_upwards [hRu_ev, hRv_ev, hCg_ev, Ioo_mem_nhdsGT zero_lt_one] with ε hRu hRv hCg hε
  have hε_pos : 0 < ε := hε.1
  have hu_le : |u ε| ≤ R := by
    rw [Real.norm_eq_abs, norm_one, mul_one] at hRu
    exact hRu.trans ((le_max_left Ru Rv).trans (le_max_left _ _))
  have hv_le : |v ε| ≤ R := by
    rw [Real.norm_eq_abs, norm_one, mul_one] at hRv
    exact hRv.trans ((le_max_right Ru Rv).trans (le_max_left _ _))
  have hwp_le : |vdpStiffTerm (u ε, v ε)| ≤ Cg' * ε := by
    rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hε_pos] at hCg
    exact hCg.trans (mul_le_mul_of_nonneg_right (le_max_left Cg 0) hε_pos.le)
  have hg_le : |vdpStiffTerm (u ε, v ε)| ≤ B := by
    have : Cg' * ε ≤ Cg' := by nlinarith [hε.2, le_max_right Cg 0]
    exact hwp_le.trans (this.trans ((by linarith : Cg' ≤ Cg' + 1).trans (le_max_left _ _)))
  have hB2 : 2 * R ^ 2 + 2 * R + 1 ≤ B := le_max_right _ _
  have hgu_le : |partialU vdpStiffTerm (u ε, v ε)| ≤ B := by
    rw [partialU_vdpStiffTerm]
    have ha := abs_sub (-2 * u ε * v ε) (1 : ℝ)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one] at ha
    have := mul_le_mul hu_le hv_le (abs_nonneg _) hR_pos.le; nlinarith
  have hgv_le : |partialV vdpStiffTerm (u ε, v ε)| ≤ B := by
    rw [partialV_vdpStiffTerm]
    have ha := abs_sub (1 : ℝ) (u ε ^ 2); rw [abs_one, abs_pow] at ha
    have : |u ε| ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  have hguu_le : |partialUU vdpStiffTerm (u ε, v ε)| ≤ B := by
    rw [partialUU_vdpStiffTerm, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hguv_le : |partialUV vdpStiffTerm (u ε, v ε)| ≤ B := by
    rw [partialUV_vdpStiffTerm, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hgvv_le : |partialVV vdpStiffTerm (u ε, v ε)| ≤ B := by
    rw [partialVV_vdpStiffTerm, abs_zero]; exact hB_pos.le
  have hrem := abs_det_sub_leading_le (α := α) (Δt := Δt) (g := vdpStiffTerm)
    le_rfl hu_le hv_le hg_le hgu_le hgv_le hguu_le hguv_le hgvv_le hε_pos hε.2.le
  have hDg_le : |twoVarDetFactor vdpStiffTerm (u ε) (v ε)| ≤ 2 * R * (1 + R ^ 2) := by
    rw [twoVarDetFactor_vdpStiffTerm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha := abs_sub (1 : ℝ) (u ε ^ 2); rw [abs_one, abs_pow] at ha
    have : |u ε| ^ 2 ≤ R ^ 2 := by gcongr
    exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
  have hdt4_nn : 0 ≤ Δt ^ 4 := by rw [show Δt ^ 4 = (Δt ^ 2) ^ 2 by ring]; positivity
  set lead := (1 / 4 : ℝ) * (Δt ^ 4 / ε ^ 3) * twoVarDetFactor vdpStiffTerm (u ε) (v ε) *
    vdpStiffTerm (u ε, v ε)
  have hlead_bd : |lead| ≤ Klead * ε⁻¹ ^ 2 := by
    rw [show lead = ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) *
        (twoVarDetFactor vdpStiffTerm (u ε) (v ε) * vdpStiffTerm (u ε, v ε)) by
          dsimp [lead]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hprod := mul_le_mul hDg_le hwp_le (abs_nonneg _) (by positivity)
    calc ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) *
          (|twoVarDetFactor vdpStiffTerm (u ε) (v ε)| * |vdpStiffTerm (u ε, v ε)|)
        ≤ ((1 / 4 : ℝ) * Δt ^ 4 / ε ^ 3) * ((2 * R * (1 + R ^ 2)) * (Cg' * ε)) := by gcongr
      _ = Klead * ε⁻¹ ^ 2 := by dsimp [Klead]; field_simp [hε_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hε_pos]
  have htri :=
    abs_add_le ((taylor2TwoVarJacobian α vdpStiffTerm Δt ε (u ε) (v ε)).det - lead) lead
  rw [sub_add_cancel] at htri; linarith

end Proposition3Analysis

end Papers.arxiv_2302_02882
