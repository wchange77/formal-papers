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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Refutation of Theorem 5 (Asymptotic Neighborhood Convergence under KL Property)

Proves under standard Lean axioms alone that Theorem 5, Part 2 (`ARXIVqmino.tex:259-271`,
Appendix A proof `ARXIVqmino.tex:526-652`) is false even when every Section 2, Section 3.1
(**both** `HasBoundedSteMismatch` and `HasBoundedEmaMismatch` simultaneously!), global
Kurdyka–Łojasiewicz (`IsSubdiffKLFun` and `HasKLPropertyAt` at `0`), stepsize
(`0 < η_k ≤ ρ / (2L)`, antitone, `∑ η_k = ∞`, `∑ η_k² < ∞`), and Theorem 5 Part 1
(`∑ 𝔼[‖x_{k+1} - x_k‖²] < ∞`) condition holds:

* `Papers.arxiv_2610_00738.theorem5_part2_disproof`: on `H = EuclideanSpace ℝ (Fin 1)` with
  `f(x) = 1 / (4 (1 + ‖x‖²))` (`L = 1`, `r = 0`, `Φ* = 0`, global KL), `Ω = PUnit`,
  `μ = dirac ()`, `m = 1`, `T_FW = 1`, `ρ = 1`, `β = 1/2`, `δ = 1`, `σ = 1`,
  `η_k = 1 / (2 (k + 1))`, and `x_0 = e₁`, iterates diverge linearly along the harmonic series
  while Part 1 (`∑ ‖x_{k+1} - x_k‖² < ∞`) holds. Consequently:
  1. For every nonempty compact set `K`, `𝔼[dist(x_k, K)] → +∞` (so `¬ Tendsto ... (𝓝 0)`).
  2. For the Appendix A subdifferential neighborhood
     `U_δ = {y ∈ dom Φ | dist(0, ∂Φ(y)) ≤ C_δ δ}` (`ARXIVqmino.tex:634`), for every `C_δ > 0`,
     `U_δ` is not compact, and for `C_δ = 0`, `U_δ = {0}` has `𝔼[dist(x_k, U_δ)] → +∞`.

## Source correspondence

* `ARXIVqmino.tex:259-271` (Theorem 5) and `ARXIVqmino.tex:526-652` (Appendix A proof):
  `theorem5_part2_disproof`.
-/

public section

namespace Papers.arxiv_2610_00738

noncomputable section

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace BigOperators NNReal

section Theorem5Helpers

private abbrev E1T5 : Type := EuclideanSpace ℝ (Fin 1)

private def u1T5 : E1T5 := WithLp.toLp 2 ![1]

private def floorQT5 {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (Int.floor (v i) : ℝ)

private def coordCLM : E1T5 →L[ℝ] ℝ := innerSL ℝ u1T5

private lemma norm_u1T5 : ‖u1T5‖ = 1 := by
  have hsq : ‖u1T5‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u1T5]
  nlinarith [norm_nonneg u1T5]

private lemma norm_smul_u1T5 (c : ℝ) : ‖c • u1T5‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_u1T5, mul_one]

private lemma coordCLM_apply (v : E1T5) : coordCLM v = v 0 := by
  change ⟪u1T5, v⟫_ℝ = v 0
  rw [PiLp.inner_apply]
  simp [u1T5]

private lemma eq_coordCLM_smul (v : E1T5) : v = coordCLM v • u1T5 := by
  rw [coordCLM_apply]
  ext i
  fin_cases i
  simp [u1T5]

private lemma norm_sq_eq_coordCLM_sq (v : E1T5) : ‖v‖ ^ 2 = (coordCLM v) ^ 2 := by
  rw [coordCLM_apply, EuclideanSpace.norm_sq_eq]
  simp

private def phiBump (t : ℝ) : ℝ := 1 / (4 * (1 + t ^ 2))

private def phiBumpDeriv (t : ℝ) : ℝ := -t / (2 * (1 + t ^ 2) ^ 2)

private lemma hasDerivAt_phiBump (t : ℝ) : HasDerivAt phiBump (phiBumpDeriv t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hnz : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (-(2 * t) / (1 + t ^ 2) ^ 2) t :=
    hd1.inv hnz
  have hd3 : HasDerivAt phiBump ((1 / 4 : ℝ) * (-(2 * t) / (1 + t ^ 2) ^ 2)) t := by
    have heq : phiBump = fun s : ℝ ↦ (1 / 4 : ℝ) * (1 + s ^ 2)⁻¹ := by
      ext s
      dsimp only [phiBump]
      have hs : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact hd2.const_mul (1 / 4 : ℝ)
  convert hd3 using 1
  dsimp only [phiBumpDeriv]
  field_simp
  ring

private lemma hasDerivAt_phiBumpDeriv (t : ℝ) :
    HasDerivAt phiBumpDeriv ((3 * t ^ 2 - 1) / (2 * (1 + t ^ 2) ^ 3)) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) ^ 1 * (2 * t)) t :=
    hbase.pow 2
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s ^ 2) ^ 2)
      (2 * (2 * (1 + t ^ 2) ^ 1 * (2 * t))) t := hsq.const_mul 2
  have hnz : 2 * (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt phiBumpDeriv _ t := hnum.div hden hnz
  convert hdiv using 1
  have hnz1 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma abs_phiBumpDeriv_sub_le (s t : ℝ) : |phiBumpDeriv s - phiBumpDeriv t| ≤ |s - t| := by
  have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ phiBumpDeriv x := fun x _ ↦
    (hasDerivAt_phiBumpDeriv x).differentiableAt
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv phiBumpDeriv x‖ ≤ 1 := fun x _ ↦ by
    rw [(hasDerivAt_phiBumpDeriv x).deriv, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (1 + x ^ 2) ^ 3), div_le_one (by positivity)]
    have htri : |3 * x ^ 2 - 1| ≤ 3 * x ^ 2 + 1 :=
      abs_le.2 ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩
    have hpoly : 3 * x ^ 2 + 1 ≤ 2 * (1 + x ^ 2) ^ 3 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    exact htri.trans hpoly
  have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (Set.mem_univ t)
    (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using hm

private lemma abs_phiBumpDeriv_le_quarter (t : ℝ) : |phiBumpDeriv t| ≤ 1 / 4 := by
  dsimp only [phiBumpDeriv]
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (1 + t ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : 2 * |t| ≤ 1 + t ^ 2 := by
    have hs : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg (|t| - 1)
    nlinarith [sq_abs t]
  have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by
    have ht : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    nlinarith
  linarith

private lemma abs_phiBumpDeriv_le_div_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    |phiBumpDeriv t| ≤ 1 / (8 * t) := by
  dsimp only [phiBumpDeriv]
  rw [abs_div, abs_neg, abs_of_pos (by linarith),
    abs_of_pos (by positivity : 0 < 2 * (1 + t ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2t : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hsq : 4 * t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
  nlinarith

private lemma etaHarmonicT5_pos (k : ℕ) : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity

private lemma etaHarmonicT5_le_half (k : ℕ) : (1 : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma etaHarmonicT5_antitone (k : ℕ) :
    (1 : ℝ) / (2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
  have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  refine div_le_div_of_nonneg_left zero_le_one hk ?_
  push_cast
  linarith

private lemma etaHarmonicT5_not_summable :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 1))) := by
  intro hs
  have hs2 : Summable (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * ((k : ℝ) + 1)))) := hs.mul_left 2
  have heq : (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * ((k : ℝ) + 1)))) =
      fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) := by
    ext k
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [heq] at hs2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hs2)

private lemma etaHarmonicT5_sq_summable :
    Summable (fun k : ℕ ↦ ((1 : ℝ) / (2 * ((k : ℝ) + 1))) ^ 2) := by
  have hp : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by simp
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hp
  have hscaled := hshift.mul_left (1 / 4 : ℝ)
  have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      fun k : ℕ ↦ ((1 : ℝ) / (2 * ((k : ℝ) + 1))) ^ 2 := by
    ext k
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rwa [heq] at hscaled

end Theorem5Helpers

/-! ### Refutation of Theorem 5, Part 2 -/

section Theorem5Disproof

/-- **Refutation of Theorem 5, Part 2 (`ARXIVqmino.tex:259-271`, Appendix A proof
`ARXIVqmino.tex:526-652`)**: on `H = EuclideanSpace ℝ (Fin 1)` with smooth lower-bounded
objective `f(x) = 1 / (4 (1 + ‖x‖²))` (`L = 1`, `r = 0`, `Φ* = 0`), which satisfies global KL
(`IsSubdiffKLFun` and `HasKLPropertyAt` at `0`), `Ω = PUnit`, `μ = dirac ()`, `m = 1`, `T_FW = 1`,
`ρ = 1`, `β = 1 / 2`, `δ = 1`, `σ = 1`, and `η_k = 1 / (2 (k + 1))`, **both**
`HasBoundedSteMismatch` and `HasBoundedEmaMismatch` hold simultaneously, Theorem 5 Part 1 holds
(`∑ 𝔼[‖x_{k+1} - x_k‖²] < ∞`), yet Part 2 fails completely:
1. For every nonempty compact set `K`, `𝔼[dist(x_k, K)] → +∞` (so `¬ Tendsto ... (𝓝 0)`).
2. For every `C_δ ≥ 0`, the subdifferential neighborhood
   `U_δ = {y ∈ dom Φ | dist(0, ∂Φ(y)) ≤ C_δ δ}` (`ARXIVqmino.tex:634`) either fails compactness
   (for every `C_δ > 0`) or has `𝔼[dist(x_k, U_δ)] → +∞` (for `C_δ = 0`). -/
theorem theorem5_part2_disproof :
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
      IsCompositeModel f gradf r L ΦStar ∧
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f r) ∧
      HasKLPropertyAt (TauCeti.erealCompositeObj f r) 0 ∧
      HasBoundedSteMismatch μ gradf x gHat δ σ ∧
      HasBoundedEmaMismatch μ gradf x gBar δ σ ∧
      (∀ ω, IsQMinoTrajectory Q r η m T_FW β lam ρ epsZ
        (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ d k ω)
        (fun k ↦ α k ω)) ∧
      (∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ) ∧
      Summable (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 1)), K.Nonempty → IsCompact K →
        Tendsto (fun k ↦ ∫ ω, Metric.infDist (x k ω) K ∂μ) atTop atTop ∧
        ¬ Tendsto (fun k ↦ ∫ ω, Metric.infDist (x k ω) K ∂μ) atTop (𝓝 0)) ∧
      (∀ C_δ : ℝ, 0 ≤ C_δ →
        let U_δ : Set (EuclideanSpace ℝ (Fin 1)) :=
          {y | TauCeti.erealCompositeObj f r y ≠ ⊥ ∧
            TauCeti.erealCompositeObj f r y ≠ ⊤ ∧
            (VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f r) y).Nonempty ∧
            Metric.infDist (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
              (VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f r) y) ≤ C_δ * δ}
        (¬ IsCompact U_δ ∨
          ¬ Tendsto (fun k ↦ ∫ ω, Metric.infDist (x k ω) U_δ ∂μ) atTop (𝓝 0)) ∧
        (0 < C_δ → ¬ IsCompact U_δ)) := by
  let μ : Measure PUnit := Measure.dirac ()
  let f : E1T5 → ℝ := fun v ↦ phiBump (coordCLM v)
  let gradf : E1T5 → E1T5 := fun v ↦ phiBumpDeriv (coordCLM v) • u1T5
  let η : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
  let pos : ℕ → ℝ := Nat.rec 1 fun k cur ↦ cur + η k / 2
  let x : ℕ → PUnit → E1T5 := fun k _ ↦ pos k • u1T5
  let gHat : ℕ → PUnit → E1T5
    | 0, _ => -u1T5
    | _ + 1, _ => -(1 / 2 : ℝ) • u1T5
  let gBar : ℕ → PUnit → E1T5 := fun _ _ ↦ -(1 / 2 : ℝ) • u1T5
  have hf_fderiv : ∀ v : E1T5, HasFDerivAt f (innerSL ℝ (gradf v)) v := fun v ↦ by
    have hd := (hasDerivAt_phiBump (coordCLM v)).comp_hasFDerivAt v coordCLM.hasFDerivAt
    have hf_eq : f = phiBump ∘ coordCLM := rfl
    have hg_eq : innerSL ℝ (gradf v) = phiBumpDeriv (coordCLM v) • coordCLM := by
      ext w
      dsimp only [gradf, coordCLM]
      simp
    rw [hf_eq, hg_eq]
    exact hd
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradf := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, hf_fderiv, fun v w ↦ ?_⟩
    rw [one_mul]
    have hdiff : gradf v - gradf w = (phiBumpDeriv (coordCLM v) - phiBumpDeriv (coordCLM w)) •
        u1T5 := by
      dsimp only [gradf]
      rw [sub_smul]
    rw [hdiff, norm_smul_u1T5]
    refine (abs_phiBumpDeriv_sub_le (coordCLM v) (coordCLM w)).trans ?_
    rw [← map_sub]
    change |⟪u1T5, v - w⟫_ℝ| ≤ ‖v - w‖
    calc |⟪u1T5, v - w⟫_ℝ| ≤ ‖u1T5‖ * ‖v - w‖ := abs_real_inner_le_norm u1T5 (v - w)
      _ = ‖v - w‖ := by rw [norm_u1T5, one_mul]
  have hcomp : IsCompositeModel f gradf (0 : E1T5 → EReal) 1 0 := by
    rw [isCompositeModel_iff]
    refine ⟨one_pos, hf_lip, TauCeti.isProper_coe (fun _ : E1T5 ↦ (0 : ℝ)),
      continuous_const.lowerSemicontinuous, ?_, fun v ↦ ?_⟩
    · have hepi : {p : E1T5 × ℝ | (0 : E1T5 → EReal) p.1 ≤ (p.2 : EReal)} =
          Set.univ ×ˢ Set.Ici (0 : ℝ) := by
        ext p; simp
      rw [hepi]
      exact convex_univ.prod (convex_Ici 0)
    · rw [TauCeti.erealCompositeObj_zero_right]
      exact EReal.coe_le_coe_iff.2 (div_nonneg zero_le_one (by positivity))
  have hf_contDiff : ContDiff ℝ 1 f := by
    have hpoly_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 1 + t ^ 2) :=
      contDiff_const.add (contDiff_id.pow 2)
    have hden_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 4 * (1 + t ^ 2)) :=
      contDiff_const.mul hpoly_cd
    have hphi_cd : ContDiff ℝ 1 phiBump :=
      contDiff_const.div hden_cd fun t ↦ by positivity
    exact hphi_cd.comp coordCLM.contDiff
  have hPhi_eq : TauCeti.erealCompositeObj f (0 : E1T5 → EReal) = fun v ↦ (f v : EReal) := by
    ext v; exact TauCeti.erealCompositeObj_zero_right f v
  have hsing : ∀ v : E1T5,
      VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) v =
        {innerSL ℝ (gradf v)} := fun v ↦ by
    rw [hPhi_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (E := E1T5) (x := v) hf_contDiff.contDiffAt, (hf_fderiv v).fderiv]
  have hKL_0 : HasKLPropertyAt (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) 0 := by
    rw [hasKLPropertyAt_iff, hPhi_eq, VariationalAnalysis.hasLocalSubdiffKLAt_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1,
      TauCeti.lojasiewiczProfile 1 (1 / 2),
      TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos ⟨by norm_num, by norm_num⟩,
      fun y _ _ _ hy_mem ↦ ?_⟩
    exfalso
    simp only [EReal.toReal_coe, mem_Ioo] at hy_mem
    have h0 : coordCLM (0 : E1T5) = 0 := map_zero coordCLM
    have hf0 : f (0 : E1T5) = 1 / 4 := by
      dsimp only [f, phiBump]
      rw [h0]
      norm_num
    have hle : f y ≤ f (0 : E1T5) := by
      rw [hf0]
      dsimp only [f, phiBump]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [sq_nonneg (coordCLM y)]
    linarith [hy_mem.1]
  have hKL_fun :
      VariationalAnalysis.IsSubdiffKLFun (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) := by
    rw [VariationalAnalysis.isSubdiffKLFun_iff]
    intro xStar _
    by_cases hx0 : xStar = 0
    · subst hx0; exact hasKLPropertyAt_iff.1 hKL_0
    · rw [hPhi_eq]
      refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
        (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_
      have hsing_x := hsing xStar
      rw [hPhi_eq] at hsing_x
      rw [hsing_x, mem_singleton_iff]
      intro h0
      have hval := congrArg (fun ξ : E1T5 →L[ℝ] ℝ ↦ ξ xStar) h0
      rw [zero_apply, innerSL_apply_apply] at hval
      have hinner : ⟪gradf xStar, xStar⟫_ℝ =
          phiBumpDeriv (coordCLM xStar) * coordCLM xStar := by
        dsimp only [gradf]
        rw [real_inner_smul_left]
        rfl
      rw [hinner] at hval
      have hc0 : coordCLM xStar = 0 := by
        dsimp only [phiBumpDeriv] at hval
        have hden : 2 * (1 + (coordCLM xStar) ^ 2) ^ 2 ≠ 0 := by positivity
        have hval' := hval.symm
        rw [div_mul_eq_mul_div, div_eq_zero_iff] at hval'
        rcases hval' with hnum | hden0
        · have hsq : (coordCLM xStar) ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.1 hsq
        · exact absurd hden0 hden
      exact hx0 (by rw [eq_coordCLM_smul xStar, hc0, zero_smul])
  have hgBar_ema : ∀ k ω, gBar k ω = emaGrad (1 / 2) (fun i ↦ gHat i ω) k := by
    intro k ω
    induction k with
    | zero =>
      rw [emaGrad_zero]
      change -(1 / 2 : ℝ) • u1T5 = (1 - (1 / 2 : ℝ)) • (-u1T5)
      module
    | succ k ih =>
      rw [emaGrad_succ, ← ih]
      change -(1 / 2 : ℝ) • u1T5 =
        (1 / 2 : ℝ) • (-(1 / 2 : ℝ) • u1T5) + (1 - (1 / 2 : ℝ)) • (-(1 / 2 : ℝ) • u1T5)
      module
  have htraj : ∀ ω, IsQMinoTrajectory floorQT5 (0 : E1T5 → EReal) η 1 1 (1 / 2) 1 1 1
      (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω) (fun k ↦ gBar k ω)
      (fun k ↦ fallbackWeight 1 k Nat.one_pos) := fun ω ↦ by
    refine isQMinoTrajectory_one_bundle floorQT5 0 η (1 / 2) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
      etaHarmonicT5_pos (fun k ↦ x k ω) (fun k ↦ gHat k ω) (fun k ↦ gBar k ω)
      (fun k ↦ gBar k ω) (fun k ↦ hgBar_ema k ω) (fun _ ↦ rfl) fun k ↦ ?_
    rw [proximalMap_zero_eq]
    dsimp only [x, gBar]
    change pos (k + 1) • u1T5 = pos k • u1T5 - η k • (-(1 / 2 : ℝ) • u1T5)
    have hrec : pos (k + 1) = pos k + η k / 2 := rfl
    rw [hrec]
    module
  have hste : HasBoundedSteMismatch μ gradf x gHat 1 1 := by
    rw [hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, zero_le_one, one_pos, fun k ↦
      ⟨measurable_const, fun _ ↦ gHat k () - gradf (x k ()), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · intro _
      cases k with
      | zero =>
        have hx0 : x 0 () = u1T5 := by change pos 0 • u1T5 = u1T5; simp [pos]
        have hc0 : coordCLM (x 0 ()) = 1 := by
          rw [hx0, coordCLM_apply]
          simp [u1T5]
        have hp1 : phiBumpDeriv 1 = -1 / 8 := by
          dsimp only [phiBumpDeriv]
          norm_num
        have hg0 : gHat 0 () = (-1 : ℝ) • u1T5 := by
          change -u1T5 = (-1 : ℝ) • u1T5
          module
        have hvec : gHat 0 () - gradf (x 0 ()) = (-7 / 8 : ℝ) • u1T5 := by
          dsimp only [gradf]
          rw [hg0, hc0, hp1]
          module
        rw [hvec, norm_smul_u1T5]
        norm_num
      | succ k' =>
        have hvec : gHat (k' + 1) () - gradf (x (k' + 1) ()) =
            (-(1 / 2 : ℝ) - phiBumpDeriv (coordCLM (x (k' + 1) ()))) • u1T5 := by
          dsimp only [gHat, gradf]
          module
        rw [hvec, norm_smul_u1T5]
        have hq := abs_phiBumpDeriv_le_quarter (coordCLM (x (k' + 1) ()))
        calc |-(1 / 2 : ℝ) - phiBumpDeriv (coordCLM (x (k' + 1) ()))|
            ≤ |-(1 / 2 : ℝ)| + |phiBumpDeriv (coordCLM (x (k' + 1) ()))| := abs_sub _ _
          _ = 1 / 2 + |phiBumpDeriv (coordCLM (x (k' + 1) ()))| := by
              rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ 1 := by linarith
    · have hfn : (fun _ : PUnit ↦ gradf (x k ()) + (gHat k () - gradf (x k ()))) =
          fun _ ↦ gHat k () := by
        ext _
        simp [add_sub_cancel]
      have hgk : gHat k = fun _ ↦ gHat k () := by funext ⟨⟩; rfl
      rw [hfn, hgk, MeasureTheory.condExp_const (measurable_const (a := x k ())).comap_le]
    · have hzero : (fun ω : PUnit ↦
          ‖gHat k ω - (gradf (x k ω) + (gHat k () - gradf (x k ())))‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ⟨⟩
        simp [add_sub_cancel]
      rw [hzero, MeasureTheory.condExp_const (measurable_const (a := x k ())).comap_le]
      exact Eventually.of_forall fun _ ↦ by norm_num
  have hema : HasBoundedEmaMismatch μ gradf x gBar 1 1 := by
    rw [hasBoundedEmaMismatch_iff, hasBoundedSteMismatch_iff]
    refine ⟨inferInstance, inferInstance, inferInstance, zero_le_one, one_pos, fun k ↦
      ⟨measurable_const, fun _ ↦ gBar k () - gradf (x k ()), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · exact integrable_dirac (by simp)
    · intro _
      have hvec : gBar k () - gradf (x k ()) =
          (-(1 / 2 : ℝ) - phiBumpDeriv (coordCLM (x k ()))) • u1T5 := by
        dsimp only [gBar, gradf]
        module
      rw [hvec, norm_smul_u1T5]
      have hq := abs_phiBumpDeriv_le_quarter (coordCLM (x k ()))
      calc |-(1 / 2 : ℝ) - phiBumpDeriv (coordCLM (x k ()))|
          ≤ |-(1 / 2 : ℝ)| + |phiBumpDeriv (coordCLM (x k ()))| := abs_sub _ _
        _ = 1 / 2 + |phiBumpDeriv (coordCLM (x k ()))| := by
            rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ 1 := by linarith
    · have hfn : (fun _ : PUnit ↦ gradf (x k ()) + (gBar k () - gradf (x k ()))) =
          fun _ ↦ gBar k () := by
        ext _
        simp [add_sub_cancel]
      have hgb : gBar k = fun _ ↦ gBar k () := rfl
      rw [hfn, hgb, MeasureTheory.condExp_const (measurable_const (a := x k ())).comap_le]
    · have hzero : (fun ω : PUnit ↦
          ‖gBar k ω - (gradf (x k ω) + (gBar k () - gradf (x k ())))‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ⟨⟩
        simp [add_sub_cancel]
      rw [hzero, MeasureTheory.condExp_const (measurable_const (a := x k ())).comap_le]
      exact Eventually.of_forall fun _ ↦ by norm_num
  refine ⟨PUnit, inferInstance, μ, inferInstance, floorQT5, f, gradf, (0 : E1T5 → EReal),
    η, 1, 1, 1 / 2, 1, 1, 1, 1, 0, 1, 1, x, gHat, gBar, gBar,
    fun k _ ↦ fallbackWeight 1 k Nat.one_pos,
    one_pos, one_pos, by norm_num, by norm_num, one_pos, le_rfl,
    fun k ↦ ⟨etaHarmonicT5_pos k, (etaHarmonicT5_le_half k).trans_eq (by norm_num)⟩,
    etaHarmonicT5_antitone, etaHarmonicT5_not_summable, etaHarmonicT5_sq_summable,
    hcomp, hKL_fun, hKL_0, hste, hema, htraj, fun _ ↦ integrable_dirac (by simp), ?_, ?_, ?_⟩
  · have hstep_eq : (fun k ↦ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) =
        fun k ↦ (1 / 4 : ℝ) * η k ^ 2 := by
      ext k
      rw [integral_dirac]
      have hdiff : x (k + 1) () - x k () = (η k / 2) • u1T5 := by
        dsimp only [x]
        have hrec : pos (k + 1) = pos k + η k / 2 := rfl
        rw [hrec]
        module
      rw [hdiff, norm_smul_u1T5, sq_abs]
      ring
    rw [hstep_eq]
    exact etaHarmonicT5_sq_summable.mul_left (1 / 4 : ℝ)
  · have hpos_eq : ∀ k, pos k = 1 + ∑ j ∈ Finset.range k, η j / 2 := by
      intro k
      induction k with
      | zero => simp [pos]
      | succ k ih =>
        have hrec : pos (k + 1) = pos k + η k / 2 := rfl
        rw [hrec, ih, Finset.sum_range_succ]
        ring
    have hnot_sum : ¬ Summable (fun j ↦ η j / 2) := by
      intro hs
      have hs2 := hs.mul_left 2
      have heq : (fun j ↦ 2 * (η j / 2)) = η := by ext j; ring
      rw [heq] at hs2
      exact etaHarmonicT5_not_summable hs2
    have htend_sum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, η j / 2) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦
        div_nonneg (etaHarmonicT5_pos j).le zero_le_two).1 hnot_sum
    have htend_pos : Tendsto pos atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by rw [hpos_eq k]; linarith) htend_sum
    have hpos_ge : ∀ k, 1 ≤ pos k := fun k ↦ by
      rw [hpos_eq k]
      have hnn : 0 ≤ ∑ j ∈ Finset.range k, η j / 2 :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (etaHarmonicT5_pos j).le zero_le_two
      linarith
    intro K hK_ne hK_cmp
    obtain ⟨R, hK_sub⟩ := hK_cmp.isBounded.subset_closedBall (0 : E1T5)
    have hdist_ge : ∀ k, pos k - R ≤ ∫ ω, Metric.infDist (x k ω) K ∂μ := fun k ↦ by
      rw [integral_dirac]
      refine (Metric.le_infDist hK_ne).2 fun y hy ↦ ?_
      have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hK_sub hy)
      have hxk : ‖x k ()‖ = pos k := by
        dsimp only [x]
        rw [norm_smul_u1T5, abs_of_pos (by linarith [hpos_ge k])]
      have htri : ‖x k ()‖ - ‖y‖ ≤ dist (x k ()) y := by
        rw [dist_eq_norm]
        exact norm_sub_norm_le (x k ()) y
      linarith
    have htend_sub : Tendsto (fun k ↦ pos k - R) atTop atTop := by
      rw [tendsto_atTop] at htend_pos ⊢
      intro B
      filter_upwards [htend_pos (B + R)] with k hk
      linarith
    have htend_dist : Tendsto (fun k ↦ ∫ ω, Metric.infDist (x k ω) K ∂μ) atTop atTop :=
      tendsto_atTop_mono hdist_ge htend_sub
    refine ⟨htend_dist, fun ht0 ↦ ?_⟩
    have h1 := Metric.tendsto_nhds.1 ht0 1 one_pos
    have h2 := tendsto_atTop.1 htend_dist 1
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    rw [Real.dist_eq, sub_zero, abs_lt] at hk1
    linarith
  · intro C_δ hC_nn
    dsimp only
    let U_δ : Set E1T5 :=
      {y | TauCeti.erealCompositeObj f (0 : E1T5 → EReal) y ≠ ⊥ ∧
        TauCeti.erealCompositeObj f (0 : E1T5 → EReal) y ≠ ⊤ ∧
        (VariationalAnalysis.limitingSubdiff
          (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) y).Nonempty ∧
        Metric.infDist (0 : E1T5 →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) y) ≤
          C_δ * 1}
    have hinf_eq : ∀ y : E1T5,
        Metric.infDist (0 : E1T5 →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj f (0 : E1T5 → EReal)) y) =
          ‖gradf y‖ := fun y ↦ by
      rw [hsing y, Metric.infDist_singleton, dist_zero_left, innerSL_apply_norm]
    have hnot_cmp : 0 < C_δ → ¬ IsCompact U_δ := fun hC_pos hcmp ↦ by
      obtain ⟨R, hsub⟩ := hcmp.isBounded.subset_closedBall (0 : E1T5)
      let t : ℝ := max 1 (max (R + 1) (1 / (8 * C_δ) + 1))
      let y : E1T5 := t • u1T5
      have ht1 : 1 ≤ t := le_max_left _ _
      have htR : R + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      have htC : 1 / (8 * C_δ) + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      have hy_mem : y ∈ U_δ := by
        refine ⟨by rw [hPhi_eq]; exact EReal.coe_ne_bot _,
          by rw [hPhi_eq]; exact EReal.coe_ne_top _,
          by rw [hsing y]; exact Set.singleton_nonempty _, ?_⟩
        rw [hinf_eq y]
        have hcoord_y : coordCLM y = t := by
          dsimp only [y]
          rw [map_smul, smul_eq_mul, coordCLM_apply]
          simp [u1T5]
        have hgrad_norm : ‖gradf y‖ = |phiBumpDeriv t| := by
          dsimp only [gradf]
          rw [hcoord_y, norm_smul_u1T5]
        rw [hgrad_norm]
        refine (abs_phiBumpDeriv_le_div_of_one_le ht1).trans ?_
        have hct : 1 / (8 * t) ≤ C_δ := by
          rw [div_le_iff₀ (by positivity)]
          have h18 : 1 / (8 * C_δ) ≤ t := by linarith
          calc (1 : ℝ) = 8 * C_δ * (1 / (8 * C_δ)) := by field_simp
            _ ≤ 8 * C_δ * t := by
                exact mul_le_mul_of_nonneg_left h18 (by positivity)
            _ = C_δ * (8 * t) := by ring
        linarith
      have hy_ball : y ∈ Metric.closedBall (0 : E1T5) R := hsub hy_mem
      rw [mem_closedBall_zero_iff, show ‖y‖ = t by
        dsimp only [y]; rw [norm_smul_u1T5, abs_of_pos (by linarith)]] at hy_ball
      linarith
    refine ⟨?_, hnot_cmp⟩
    rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
    · right
      have hU_eq : U_δ = {0} := by
        ext y
        simp only [U_δ, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, _, hle⟩
          rw [hinf_eq y, zero_mul] at hle
          have hn0 : ‖gradf y‖ = 0 := le_antisymm hle (norm_nonneg _)
          have hphi0 : phiBumpDeriv (coordCLM y) = 0 := by
            dsimp only [gradf] at hn0
            rwa [norm_smul_u1T5, abs_eq_zero] at hn0
          have hc0 : coordCLM y = 0 := by
            dsimp only [phiBumpDeriv] at hphi0
            have hden : 2 * (1 + (coordCLM y) ^ 2) ^ 2 ≠ 0 := by positivity
            rw [div_eq_zero_iff] at hphi0
            rcases hphi0 with hnum | hden0
            · linarith
            · exact absurd hden0 hden
          rw [eq_coordCLM_smul y, hc0, zero_smul]
        · rintro rfl
          refine ⟨by rw [hPhi_eq]; exact EReal.coe_ne_bot _,
            by rw [hPhi_eq]; exact EReal.coe_ne_top _,
            by rw [hsing 0]; exact Set.singleton_nonempty _, ?_⟩
          rw [hinf_eq 0, zero_mul]
          dsimp only [gradf]
          rw [map_zero]
          simp [phiBumpDeriv]
      change ¬ Tendsto (fun k ↦ ∫ ω, Metric.infDist (x k ω) U_δ ∂μ) atTop (𝓝 0)
      rw [hU_eq]
      intro ht0
      have hpos_eq : ∀ k, pos k = 1 + ∑ j ∈ Finset.range k, η j / 2 := by
        intro k
        induction k with
        | zero => simp [pos]
        | succ k ih =>
          have hrec : pos (k + 1) = pos k + η k / 2 := rfl
          rw [hrec, ih, Finset.sum_range_succ]
          ring
      have hnot_sum : ¬ Summable (fun j ↦ η j / 2) := by
        intro hs
        have hs2 := hs.mul_left 2
        have heq : (fun j ↦ 2 * (η j / 2)) = η := by ext j; ring
        rw [heq] at hs2
        exact etaHarmonicT5_not_summable hs2
      have htend_sum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, η j / 2) atTop atTop :=
        (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦
          div_nonneg (etaHarmonicT5_pos j).le zero_le_two).1 hnot_sum
      have htend_pos : Tendsto pos atTop atTop :=
        tendsto_atTop_mono (fun k ↦ by rw [hpos_eq k]; linarith) htend_sum
      have hpos_ge : ∀ k, 1 ≤ pos k := fun k ↦ by
        rw [hpos_eq k]
        have hnn : 0 ≤ ∑ j ∈ Finset.range k, η j / 2 :=
          Finset.sum_nonneg fun j _ ↦ div_nonneg (etaHarmonicT5_pos j).le zero_le_two
        linarith
      have hdist0 : (fun k ↦ ∫ ω, Metric.infDist (x k ω) ({0} : Set E1T5) ∂μ) = pos := by
        ext k
        rw [integral_dirac, Metric.infDist_singleton, dist_zero_right]
        dsimp only [x]
        rw [norm_smul_u1T5, abs_of_pos (by linarith [hpos_ge k])]
      rw [hdist0] at ht0
      have h1 := Metric.tendsto_nhds.1 ht0 1 one_pos
      have h2 := tendsto_atTop.1 htend_pos 1
      obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
      rw [Real.dist_eq, sub_zero, abs_lt] at hk1
      linarith
    · exact Or.inl (hnot_cmp hC_pos)

end Theorem5Disproof

end

end Papers.arxiv_2610_00738
