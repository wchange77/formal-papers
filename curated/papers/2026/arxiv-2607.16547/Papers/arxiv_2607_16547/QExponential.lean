module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideitsu Hino, "Projective Maximum Entropy:
   Universality and Acceptance-Region Calibration", arXiv:2607.16547v1,
   https://arxiv.org/abs/2607.16547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_16547.ProjectiveCone

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Universal `$q$-Exponential` Optimizers, Two-Integral Scores, and Radial Scale Invariance

This file formalizes the universal `$q$-exponential` maximum-entropy representation under linear
moment constraints, the regular two-integral composite-score characterization, and radial scale
invariance of Hölder composite scores from Hideitsu Hino, *"Projective Maximum Entropy:
Universality and Acceptance-Region Calibration"*, `arXiv:2607.16547v1`, under standard Lean axioms.

## Main declarations

* `qExpDensity`, `qExpDensity_mem_argmaxSet_of_pos`, `mem_argmaxSet_iff_ae_eq_qExpDensity_of_pos`,
  `qExpDensity_mem_argmaxSet_of_neg`, `mem_argmaxSet_iff_ae_eq_qExpDensity_of_neg`: Deformed
  `$q$-exponential` family, global sufficiency, and `μ₀`-a.e. uniqueness (`0 < γ`, `-1 < γ < 0`).
* `exists_qExpDensity_ae_of_mem_argmaxSet`, `slater_interior_witness_unitInterval`,
  `tendsto_qExpDensity_shannon_limit`: Infinite-dimensional KKT necessity under Slater's interior
  moment condition, `[0, 1]` Slater witness, and `γ → 0` Shannon limit.
* `twoIntegralScore`, `scale_equivariant_generator_dichotomy`,
  `argmaxSet_twoIntegralScore_power_branch`,
  `expFamilyDensity_mem_argmaxSet_twoIntegralScore_log_branch`: Two-integral composite-score
  generator dichotomy and power/logarithmic maximum-entropy families.
* `holderCompositeScore_smul_right`, `holderCompositeScore_radial_invariant_iff`,
  `holderCompositeScore_radial_invariant_iff_of_disjoint`, `pseudoSphericalScore_smul_right`,
  `not_radial_invariant_densityPowerGenerator`: Radial rescaling law, pseudo-spherical
  radial-invariance characterization, and density-power contrast witness.

## Source correspondence

* Section 4, Theorem 2, Eq. (13) (`projective_MaxEnt_arXiv.tex:412-442`) — `qExpDensity`,
  `qExpDensity_mem_argmaxSet_of_pos`, `mem_argmaxSet_iff_ae_eq_qExpDensity_of_pos`,
  `qExpDensity_mem_argmaxSet_of_neg`, `mem_argmaxSet_iff_ae_eq_qExpDensity_of_neg`,
  `exists_qExpDensity_ae_of_mem_argmaxSet`, `slater_interior_witness_unitInterval`.
* Section 4, Corollary 3 (`projective_MaxEnt_arXiv.tex:444-449`) —
  `tendsto_qExpDensity_shannon_limit`.
* Section 3.3, Corollary 2 (`projective_MaxEnt_arXiv.tex:384-406`) — `twoIntegralScore`,
  `scale_equivariant_generator_dichotomy`, `argmaxSet_twoIntegralScore_power_branch`,
  `expFamilyDensity`, `shannonFeasibleSection`,
  `expFamilyDensity_mem_argmaxSet_twoIntegralScore_log_branch`,
  `mem_argmaxSet_twoIntegralScore_log_branch_iff_ae_eq`.
* Section 7, Eq. (23), Lemma 1 (`projective_MaxEnt_arXiv.tex:586-633`) —
  `holderCompositeScore_smul_right`, `holderCompositeScore_radial_invariant_pos`,
  `holderCompositeScore_radial_invariant_iff`,
  `holderCompositeScore_radial_invariant_iff_of_disjoint`,
  `holderCompositeScore_eq_neg_rpow_pseudoSphericalScore`, `pseudoSphericalScore_smul_right`,
  `densityPowerGenerator`, `neg_rpow_le_densityPowerGenerator`,
  `not_radial_invariant_densityPowerGenerator`.
-/

public section

namespace Papers.arxiv_2607_16547

open MeasureTheory Filter
open scoped Topology

section Helpers
private theorem rpow_tangent_pos_pair {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) ≤ b ^ (1 + γ) ∧
      (a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) = b ^ (1 + γ) ↔ b = a) := by
  have h1γ : 0 < 1 + γ := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow h1γ.ne', Real.zero_rpow hγ.ne']; simp only [mul_zero, zero_mul, add_zero]
    refine ⟨Real.rpow_nonneg hb (1 + γ), ⟨fun hEq ↦ ?_, fun hba ↦ by subst hba; simp [h1γ.ne']⟩⟩
    by_contra hb0; exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hb (Ne.symm hb0)) (1 + γ)).ne hEq
  · have hw : 1 / (1 + γ) + γ / (1 + γ) = 1 := by rw [← add_div, div_self h1γ.ne']
    have ha_split : a ^ (1 + γ) = a ^ γ * a := by rw [Real.rpow_add ha_pos, Real.rpow_one, mul_comm]
    have hlhs : (b ^ (1 + γ)) ^ (1 / (1 + γ)) * (a ^ (1 + γ)) ^ (γ / (1 + γ)) = b * a ^ γ := by
      rw [← Real.rpow_mul hb, mul_one_div_cancel h1γ.ne', Real.rpow_one,
        ← Real.rpow_mul ha, mul_div_cancel₀ γ h1γ.ne']
    have hrhs : (1 + γ) * (1 / (1 + γ) * b ^ (1 + γ) + γ / (1 + γ) * a ^ (1 + γ)) =
        b ^ (1 + γ) + γ * a ^ (1 + γ) := by field_simp [h1γ.ne']
    refine ⟨?_, ⟨fun hEq ↦ ?_, fun hba ↦ by subst hba; ring⟩⟩
    · have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one h1γ.le)
        (div_nonneg hγ.le h1γ.le) (Real.rpow_nonneg hb (1 + γ)) (Real.rpow_nonneg ha (1 + γ)) hw
      rw [hlhs] at hgm; have hmul := mul_le_mul_of_nonneg_left hgm h1γ.le
      rw [hrhs, ha_split] at hmul; rw [ha_split]
      linarith [show (1 + γ) * (b * a ^ γ) = (1 + γ) * a ^ γ * (b - a) + (1 + γ) * (a ^ γ * a)
        by ring]
    · have hgm_eq : (b ^ (1 + γ)) ^ (1 / (1 + γ)) * (a ^ (1 + γ)) ^ (γ / (1 + γ)) =
          1 / (1 + γ) * b ^ (1 + γ) + γ / (1 + γ) * a ^ (1 + γ) := by
        rw [hlhs]; apply mul_left_cancel₀ h1γ.ne'; rw [hrhs, ← hEq, ha_split]; ring
      have hpow_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (div_pos one_pos h1γ)
        (div_pos hγ h1γ) (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha _) hw).mp hgm_eq
      simpa only [← Real.rpow_mul hb, ← Real.rpow_mul ha, mul_one_div_cancel h1γ.ne',
        Real.rpow_one] using congrArg (fun t : ℝ ↦ t ^ (1 / (1 + γ))) hpow_eq
private theorem rpow_tangent_neg_pair {γ a b : ℝ} (hγ_gt : -1 < γ) (hγ_lt : γ < 0)
    (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ (1 + γ) ≤ a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) ∧
      (b ^ (1 + γ) = a ^ (1 + γ) + (1 + γ) * a ^ γ * (b - a) ↔ b = a) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hw : (1 + γ) + (-γ) = 1 := by ring
  have haγ_pos : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
  have ha_split : a ^ (1 + γ) = a ^ γ * a := by rw [Real.rpow_add ha, Real.rpow_one, mul_comm]
  have hlhs : (a ^ γ * b) ^ (1 + γ) * (a ^ (1 + γ)) ^ (-γ) = b ^ (1 + γ) := by
    rw [Real.mul_rpow haγ_pos.le hb, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
      mul_right_comm, ← Real.rpow_add ha, show γ * (1 + γ) + (1 + γ) * -γ = 0 by ring,
      Real.rpow_zero, one_mul]
  refine ⟨?_, ⟨fun hEq ↦ ?_, fun hba ↦ by subst hba; ring⟩⟩
  · have hgm := Real.geom_mean_le_arith_mean2_weighted h1γ.le (by linarith)
      (mul_nonneg haγ_pos.le hb) (Real.rpow_nonneg ha.le (1 + γ)) hw
    rw [hlhs, ha_split] at hgm; rw [ha_split]; exact hgm.trans_eq (by ring)
  · have hgm_eq : (a ^ γ * b) ^ (1 + γ) * (a ^ (1 + γ)) ^ (-γ) =
        (1 + γ) * (a ^ γ * b) + (-γ) * a ^ (1 + γ) := by rw [hlhs, hEq, ha_split]; ring
    have hz_eq := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h1γ (by linarith)
      (mul_nonneg haγ_pos.le hb) (Real.rpow_nonneg ha.le (1 + γ)) hw).mp hgm_eq
    rw [ha_split] at hz_eq; exact mul_left_cancel₀ haγ_pos.ne' hz_eq
end Helpers

section QExponential
variable {X : Type*}

/-- Deformed `$q$-exponential` density family `[a + ∑ j, λ_j T_j(x)]_+^{1/γ}` (`0 < γ`) and
`(a + ∑ j, λ_j T_j(x))^{1/γ}` (`γ ≤ 0`). -/
@[expose] noncomputable def qExpDensity (γ : ℝ) {m : ℕ} (T : X → (Fin m → ℝ)) (a : ℝ)
    (lam : Fin m → ℝ) (x : X) : ℝ :=
  if 0 < γ then (max (a + ∑ j, lam j * T x j) 0) ^ (1 / γ) else (a + ∑ j, lam j * T x j) ^ (1 / γ)
theorem qExpDensity_def (γ : ℝ) {m : ℕ} (T : X → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ) (x : X) :
    qExpDensity γ T a lam x = if 0 < γ then (max (a + ∑ j, lam j * T x j) 0) ^ (1 / γ)
      else (a + ∑ j, lam j * T x j) ^ (1 / γ) := rfl

/-- Evaluation of `qExpDensity` in the positive deformation regime `0 < γ`. -/
theorem qExpDensity_of_pos {γ : ℝ} {m : ℕ} (T : X → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ)
    (x : X) (hγ : 0 < γ) :
    qExpDensity γ T a lam x = (max (a + ∑ j, lam j * T x j) 0) ^ (1 / γ) := by
  rw [qExpDensity_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Evaluation of `qExpDensity` in the negative deformation regime `γ < 0`. -/
theorem qExpDensity_of_neg {γ : ℝ} {m : ℕ} (T : X → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ)
    (x : X) (hγ : γ < 0) : qExpDensity γ T a lam x = (a + ∑ j, lam j * T x j) ^ (1 / γ) := by
  rw [qExpDensity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hγ)

/-- Nonnegativity of `qExpDensity` when `0 < γ` or `0 ≤ a + ∑ j, lam j * T x j`. -/
theorem qExpDensity_nonneg {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)} {a : ℝ} {lam : Fin m → ℝ} {x : X}
    (h : 0 < γ ∨ 0 ≤ a + ∑ j, lam j * T x j) : 0 ≤ qExpDensity γ T a lam x := by
  rw [qExpDensity_def]; split_ifs with hpos
  · exact Real.rpow_nonneg (le_max_right _ _) (1 / γ)
  · exact Real.rpow_nonneg (h.resolve_left hpos) (1 / γ)

/-- Strict positivity of `qExpDensity` when `γ < 0` and the affine bracket is strictly positive. -/
theorem qExpDensity_pos_of_neg {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)} {a : ℝ} {lam : Fin m → ℝ}
    {x : X} (hγ : γ < 0) (hbr : 0 < a + ∑ j, lam j * T x j) : 0 < qExpDensity γ T a lam x := by
  rw [qExpDensity_of_neg T a lam x hγ]; exact Real.rpow_pos_of_pos hbr (1 / γ)
private theorem qExpDensity_rpow_gamma_of_pos {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {a : ℝ} {lam : Fin m → ℝ} (hγ : 0 < γ) (x : X) :
    (qExpDensity γ T a lam x) ^ γ = max (a + ∑ j, lam j * T x j) 0 := by
  rw [qExpDensity_of_pos T a lam x hγ, ← Real.rpow_mul (le_max_right _ _),
    one_div_mul_cancel hγ.ne', Real.rpow_one]
private theorem qExpDensity_linear_mul_self_of_pos {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {a : ℝ} {lam : Fin m → ℝ} (hγ : 0 < γ) (x : X) :
    (a + ∑ j, lam j * T x j) * qExpDensity γ T a lam x =
      (qExpDensity γ T a lam x) ^ (1 + γ) := by
  let L := a + ∑ j, lam j * T x j
  have hnn : 0 ≤ qExpDensity γ T a lam x := qExpDensity_nonneg (Or.inl hγ)
  have hsplit : (qExpDensity γ T a lam x) ^ (1 + γ) =
      (qExpDensity γ T a lam x) ^ γ * qExpDensity γ T a lam x := by
    rw [Real.rpow_add' hnn (by linarith), Real.rpow_one, mul_comm]
  rw [hsplit, qExpDensity_rpow_gamma_of_pos hγ x]
  rcases le_or_gt 0 L with hL | hL
  · change L * _ = max L 0 * _; rw [max_eq_left hL]
  · change L * _ = max L 0 * _
    have hp0 : qExpDensity γ T a lam x = 0 := by
      rw [qExpDensity_of_pos T a lam x hγ]; change (max L 0) ^ (1 / γ) = 0
      rw [max_eq_right hL.le, Real.zero_rpow (one_div_ne_zero hγ.ne')]
    rw [hp0, mul_zero, mul_zero]

section MeasureOptimality
variable [MeasurableSpace X]
private theorem integrable_stat_mul_of_abs {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r : X → ℝ} (hT : Measurable T) (hr_nn : ∀ x, 0 ≤ r x) (hr_int : Integrable r μ₀)
    (hr_abs : ∀ j, Integrable (fun x ↦ |T x j| * r x) μ₀) (j : Fin m) :
    Integrable (fun x ↦ T x j * r x) μ₀ :=
  (hr_abs j).mono' (((measurable_pi_iff.mp hT j).aestronglyMeasurable).mul
    hr_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr_nn x)])
private theorem integrable_and_integral_affine_mul {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {q : X → ℝ} (hT : Measurable T) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q μ₀)
    (hq_abs : ∀ j, Integrable (fun x ↦ |T x j| * q x) μ₀) (a : ℝ) (lam : Fin m → ℝ) :
    Integrable (fun x ↦ (a + ∑ j, lam j * T x j) * q x) μ₀ ∧
      ∫ x, (a + ∑ j, lam j * T x j) * q x ∂μ₀ =
        a * (∫ x, q x ∂μ₀) + ∑ j, lam j * ∫ x, T x j * q x ∂μ₀ := by
  have hTj : ∀ j, Integrable (fun x ↦ lam j * (T x j * q x)) μ₀ := fun j ↦
    (integrable_stat_mul_of_abs hT hq_nn hq_int hq_abs j).const_mul (lam j)
  have hsum_int := integrable_finsetSum Finset.univ fun j _ ↦ hTj j
  rw [show (fun x ↦ (a + ∑ j, lam j * T x j) * q x) =
      fun x ↦ a * q x + ∑ j, lam j * (T x j * q x) by
    ext x; rw [add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_assoc (lam j) (T x j) (q x))]
  refine ⟨(hq_int.const_mul a).add hsum_int, ?_⟩
  trans (∫ x, a * q x ∂μ₀) + ∫ x, (∑ j, lam j * (T x j * q x)) ∂μ₀
  · exact integral_add (hq_int.const_mul a) hsum_int
  · rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hTj j]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_const_mul (lam j) _)
private theorem affine_mul_feasibleSection {μ₀ : Measure X} {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {τ : Fin m → ℝ} {q : X → ℝ} (hT : Measurable T) (hq : q ∈ feasibleSection μ₀ γ T τ)
    (a : ℝ) (lam : Fin m → ℝ) :
    Integrable (fun x ↦ (a + ∑ j, lam j * T x j) * q x) μ₀ ∧
      ∫ x, (a + ∑ j, lam j * T x j) * q x ∂μ₀ = a + ∑ j, lam j * τ j := by
  have hq_mem := mem_feasibleSection_iff.mp hq
  have hq_cone := mem_positiveCone_iff.mp hq_mem.1
  obtain ⟨hint, hval⟩ :=
    integrable_and_integral_affine_mul hT hq_cone.1 hq_cone.2.1 hq_mem.2.2.1 a lam
  refine ⟨hint, ?_⟩; rw [hval, hq_mem.2.1, mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun hq_mem.2.2.2 j])
private theorem mem_argmaxSet_iff_ae_eq_of_mem {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {p₀ q : X → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F)
    (hp₀_max : p₀ ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F)) :
    q ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) ↔
      q ∈ feasibleSection μ₀ γ T τ ∧ q =ᵐ[μ₀] p₀ := by
  refine ⟨fun hq_max ↦ ⟨(mem_argmaxSet_iff.mp hq_max).1,
    ae_eq_of_mem_argmaxSet_sectionEntropy hγ_gt hγ_ne hF hq_max hp₀_max⟩, fun ⟨hq_f, hq_ae⟩ ↦ ?_⟩
  rw [mem_argmaxSet_iff]; refine ⟨hq_f, fun r hr ↦ ?_⟩
  rw [sectionEntropy_def μ₀ γ F q, integral_congr_ae
    (hq_ae.mono fun _ hx ↦ congrArg (fun t : ℝ ↦ t ^ (1 + γ)) hx),
    ← sectionEntropy_def μ₀ γ F p₀]
  exact (mem_argmaxSet_iff.mp hp₀_max).2 r hr

/-- Global sufficiency (`0 < γ`): any feasible `$q$-exponential` density globally maximizes every
`γ`-admissible projective entropy over `feasibleSection μ₀ γ T τ`. -/
theorem qExpDensity_mem_argmaxSet_of_pos {μ₀ : Measure X} {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {τ : Fin m → ℝ} {F : ℝ → ℝ} {a : ℝ} {lam : Fin m → ℝ} (hγ : 0 < γ) (hT : Measurable T)
    (hF : IsAdmissibleTransform γ F) (hp₀ : qExpDensity γ T a lam ∈ feasibleSection μ₀ γ T τ) :
    qExpDensity γ T a lam ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) := by
  set p₀ := qExpDensity γ T a lam
  have hp₀_mem := mem_feasibleSection_iff.mp hp₀; have hp₀_cone := mem_positiveCone_iff.mp hp₀_mem.1
  rw [mem_argmaxSet_iff]; refine ⟨hp₀, fun q hq ↦ ?_⟩
  have hq_mem := mem_feasibleSection_iff.mp hq; have hq_cone := mem_positiveCone_iff.mp hq_mem.1
  have hcross_int : Integrable (fun x ↦ (p₀ x) ^ γ * q x) μ₀ := by
    simpa only [mul_comm] using integrable_mul_rpow_of_mem_positiveCone hγ hq_mem.1 hp₀_mem.1
  obtain ⟨hq_aff_int, hq_aff_val⟩ := affine_mul_feasibleSection hT hq a lam
  obtain ⟨-, hp₀_aff_val⟩ := affine_mul_feasibleSection hT hp₀ a lam
  have hp₀_le_cross : ∫ x, (p₀ x) ^ (1 + γ) ∂μ₀ ≤ ∫ x, (p₀ x) ^ γ * q x ∂μ₀ := by
    rw [show (fun x ↦ (p₀ x) ^ (1 + γ)) = fun x ↦ (a + ∑ j, lam j * T x j) * p₀ x from
      funext fun x ↦ (qExpDensity_linear_mul_self_of_pos hγ x).symm, hp₀_aff_val, ← hq_aff_val]
    refine integral_mono hq_aff_int hcross_int fun x ↦ ?_
    rw [qExpDensity_rpow_gamma_of_pos hγ x]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hq_cone.1 x)
  have hpt : ∀ x, (p₀ x) ^ (1 + γ) + (1 + γ) * ((p₀ x) ^ γ * q x - (p₀ x) ^ (1 + γ)) ≤
      (q x) ^ (1 + γ) := fun x ↦ by
    have hsplit : (p₀ x) ^ (1 + γ) = (p₀ x) ^ γ * p₀ x := by
      rw [Real.rpow_add' (hp₀_cone.1 x) (by linarith), Real.rpow_one, mul_comm]
    linarith [(rpow_tangent_pos_pair hγ (hp₀_cone.1 x) (hq_cone.1 x)).1,
      show (1 + γ) * (p₀ x) ^ γ * (q x - p₀ x) =
        (1 + γ) * ((p₀ x) ^ γ * q x - (p₀ x) ^ (1 + γ)) by rw [hsplit]; ring]
  have hsub_int : Integrable (fun x ↦ (p₀ x) ^ γ * q x - (p₀ x) ^ (1 + γ)) μ₀ :=
    hcross_int.sub hp₀_cone.2.2.2
  have hint_le := integral_mono (hp₀_cone.2.2.2.add (hsub_int.const_mul (1 + γ))) hq_cone.2.2.2 hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hp₀_cone.2.2.2 (hsub_int.const_mul (1 + γ)), integral_const_mul,
    show ∫ x, ((p₀ x) ^ γ * q x - (p₀ x) ^ (1 + γ)) ∂μ₀ =
      (∫ x, (p₀ x) ^ γ * q x ∂μ₀) - ∫ x, (p₀ x) ^ (1 + γ) ∂μ₀ from
      integral_sub hcross_int hp₀_cone.2.2.2] at hint_le
  rw [sectionEntropy_def, sectionEntropy_def]
  exact ((isAdmissibleTransform_iff.mp hF).1 hγ).le_iff_ge
    (integral_rpow_pos_of_mem_positiveCone (by linarith) hq_mem.1)
    (integral_rpow_pos_of_mem_positiveCone (by linarith) hp₀_mem.1) |>.mpr
    (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + γ) (sub_nonneg.mpr hp₀_le_cross)])

/-- Complete maximizer characterization (`0 < γ`) when a feasible `$q$-exponential` density
exists. -/
theorem mem_argmaxSet_iff_ae_eq_qExpDensity_of_pos {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {a : ℝ} {lam : Fin m → ℝ} {q : X → ℝ}
    (hγ : 0 < γ) (hT : Measurable T) (hF : IsAdmissibleTransform γ F)
    (hp₀ : qExpDensity γ T a lam ∈ feasibleSection μ₀ γ T τ) :
    q ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) ↔
      q ∈ feasibleSection μ₀ γ T τ ∧ q =ᵐ[μ₀] qExpDensity γ T a lam :=
  mem_argmaxSet_iff_ae_eq_of_mem (by linarith) hγ.ne' hF
    (qExpDensity_mem_argmaxSet_of_pos hγ hT hF hp₀)

/-- Global sufficiency (`-1 < γ < 0`): any feasible `$q$-exponential` density with `μ₀`-a.e.
strictly positive affine bracket maximizes every `γ`-admissible projective entropy. -/
theorem qExpDensity_mem_argmaxSet_of_neg {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {a : ℝ} {lam : Fin m → ℝ}
    (hγ_gt : -1 < γ) (hγ_lt : γ < 0) (hT : Measurable T) (hF : IsAdmissibleTransform γ F)
    (hp₀ : qExpDensity γ T a lam ∈ feasibleSection μ₀ γ T τ)
    (hpos : ∀ᵐ x ∂μ₀, 0 < a + ∑ j, lam j * T x j) :
    qExpDensity γ T a lam ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) := by
  set p₀ := qExpDensity γ T a lam
  have hp₀_mem := mem_feasibleSection_iff.mp hp₀; have hp₀_cone := mem_positiveCone_iff.mp hp₀_mem.1
  rw [mem_argmaxSet_iff]; refine ⟨hp₀, fun q hq ↦ ?_⟩
  have hq_mem := mem_feasibleSection_iff.mp hq; have hq_cone := mem_positiveCone_iff.mp hq_mem.1
  let L : X → ℝ := fun x ↦ a + ∑ j, lam j * T x j
  obtain ⟨hLq_int, hLq_val⟩ := affine_mul_feasibleSection hT hq a lam
  obtain ⟨hLp₀_int, hLp₀_val⟩ := affine_mul_feasibleSection hT hp₀ a lam
  have hae_le : (fun x ↦ (q x) ^ (1 + γ)) ≤ᵐ[μ₀]
      fun x ↦ (p₀ x) ^ (1 + γ) + (1 + γ) * (L x * q x - L x * p₀ x) := by
    filter_upwards [hpos] with x hx
    have hp₀_rpow : (p₀ x) ^ γ = L x := by
      dsimp only [p₀, L]; rw [qExpDensity_of_neg T a lam x hγ_lt, ← Real.rpow_mul hx.le,
        one_div_mul_cancel hγ_lt.ne, Real.rpow_one]
    have htan := (rpow_tangent_neg_pair hγ_gt hγ_lt (qExpDensity_pos_of_neg hγ_lt hx)
      (hq_cone.1 x)).1
    rw [hp₀_rpow] at htan
    linarith [show (1 + γ) * L x * (q x - p₀ x) = (1 + γ) * (L x * q x - L x * p₀ x) by ring]
  have hsub_int : Integrable (fun x ↦ L x * q x - L x * p₀ x) μ₀ := hLq_int.sub hLp₀_int
  have hint_le := integral_mono_ae hq_cone.2.2.2
    (hp₀_cone.2.2.2.add (hsub_int.const_mul (1 + γ))) hae_le
  dsimp only [Pi.add_apply] at hint_le
  have hsub_val : ∫ x, (L x * q x - L x * p₀ x) ∂μ₀ = 0 := by
    trans (∫ x, L x * q x ∂μ₀) - ∫ x, L x * p₀ x ∂μ₀
    · exact integral_sub hLq_int hLp₀_int
    · dsimp only [L]; rw [hLq_val, hLp₀_val, sub_self]
  rw [integral_add hp₀_cone.2.2.2 (hsub_int.const_mul (1 + γ)), integral_const_mul,
    hsub_val, mul_zero, add_zero] at hint_le
  rw [sectionEntropy_def, sectionEntropy_def]
  exact ((isAdmissibleTransform_iff.mp hF).2 ⟨hγ_gt, hγ_lt⟩).le_iff_le
    (integral_rpow_pos_of_mem_positiveCone hγ_gt hq_mem.1)
    (integral_rpow_pos_of_mem_positiveCone hγ_gt hp₀_mem.1) |>.mpr hint_le

/-- Complete maximizer characterization (`-1 < γ < 0`) when a feasible `$q$-exponential` density
with `μ₀`-a.e. positive bracket exists. -/
theorem mem_argmaxSet_iff_ae_eq_qExpDensity_of_neg {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {a : ℝ} {lam : Fin m → ℝ} {q : X → ℝ}
    (hγ_gt : -1 < γ) (hγ_lt : γ < 0) (hT : Measurable T) (hF : IsAdmissibleTransform γ F)
    (hp₀ : qExpDensity γ T a lam ∈ feasibleSection μ₀ γ T τ)
    (hpos : ∀ᵐ x ∂μ₀, 0 < a + ∑ j, lam j * T x j) :
    q ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F) ↔
      q ∈ feasibleSection μ₀ γ T τ ∧ q =ᵐ[μ₀] qExpDensity γ T a lam :=
  mem_argmaxSet_iff_ae_eq_of_mem hγ_gt hγ_lt.ne hF
    (qExpDensity_mem_argmaxSet_of_neg hγ_gt hγ_lt hT hF hp₀ hpos)
private def kktCone (μ₀ : Measure X) (γ : ℝ) {m : ℕ} (T : X → (Fin m → ℝ)) : Set (X → ℝ) :=
  { r : X → ℝ | (∀ x, 0 ≤ r x) ∧ Integrable r μ₀ ∧
      Integrable (fun x ↦ (r x) ^ (1 + γ)) μ₀ ∧ ∀ j, Integrable (fun x ↦ |T x j| * r x) μ₀ }
private theorem zero_mem_kktCone {μ₀ : Measure X} {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    (hγ : -1 < γ) : (0 : X → ℝ) ∈ kktCone μ₀ γ T := by
  have h1γ : 0 < 1 + γ := by linarith
  refine ⟨fun _ ↦ le_rfl, integrable_zero X ℝ μ₀, ?_, fun j ↦ ?_⟩
  · rw [show (fun x : X ↦ ((0 : X → ℝ) x) ^ (1 + γ)) = 0 from funext fun _ ↦ Real.zero_rpow h1γ.ne']
    exact integrable_zero X ℝ μ₀
  · rw [show (fun x : X ↦ |T x j| * (0 : X → ℝ) x) = 0 from funext fun _ ↦ mul_zero _]
    exact integrable_zero X ℝ μ₀
private theorem smul_mem_kktCone {μ₀ : Measure X} {γ c : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r : X → ℝ} (hc : 0 ≤ c) (hr : r ∈ kktCone μ₀ γ T) : c • r ∈ kktCone μ₀ γ T := by
  rcases hr with ⟨hnn, hint, hrpow, habs⟩
  refine ⟨fun x ↦ mul_nonneg hc (hnn x), hint.smul c,
    (funext fun x ↦ Real.mul_rpow hc (hnn x)) ▸ hrpow.const_mul (c ^ (1 + γ)), fun j ↦ ?_⟩
  exact (show (fun x ↦ |T x j| * (c • r) x) = fun x ↦ c * (|T x j| * r x) from
    funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) ▸ (habs j).const_mul c
private theorem add_mem_kktCone {μ₀ : Measure X} {γ : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r₁ r₂ : X → ℝ} (hγ : -1 < γ) (hr₁ : r₁ ∈ kktCone μ₀ γ T) (hr₂ : r₂ ∈ kktCone μ₀ γ T) :
    r₁ + r₂ ∈ kktCone μ₀ γ T := by
  rcases hr₁ with ⟨hnn₁, hint₁, hrpow₁, habs₁⟩; rcases hr₂ with ⟨hnn₂, hint₂, hrpow₂, habs₂⟩
  have h1γ : 0 < 1 + γ := by linarith
  have hnn : ∀ x, 0 ≤ (r₁ + r₂) x := fun x ↦ add_nonneg (hnn₁ x) (hnn₂ x)
  have hint : Integrable (r₁ + r₂) μ₀ := hint₁.add hint₂
  refine ⟨hnn, hint, ?_, fun j ↦ (show (fun x ↦ |T x j| * (r₁ + r₂) x) =
      fun x ↦ |T x j| * r₁ x + |T x j| * r₂ x from
    funext fun _ ↦ by simp only [Pi.add_apply]; ring) ▸ (habs₁ j).add (habs₂ j)⟩
  refine ((hrpow₁.add hrpow₂).const_mul (2 ^ (1 + γ))).mono'
    ((continuous_id.rpow_const fun _ ↦ Or.inr h1γ.le).comp_aestronglyMeasurable
      hint.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn x) (1 + γ))]
  have hmax_pow : (max (r₁ x) (r₂ x)) ^ (1 + γ) ≤ (r₁ x) ^ (1 + γ) + (r₂ x) ^ (1 + γ) := by
    rcases le_total (r₁ x) (r₂ x) with h12 | h21 <;> [rw [max_eq_right h12]; rw [max_eq_left h21]]
    · exact le_add_of_nonneg_left (Real.rpow_nonneg (hnn₁ x) (1 + γ))
    · exact le_add_of_nonneg_right (Real.rpow_nonneg (hnn₂ x) (1 + γ))
  exact (Real.rpow_le_rpow (hnn x) (show r₁ x + r₂ x ≤ 2 * max (r₁ x) (r₂ x) by
      linarith [le_max_left (r₁ x) (r₂ x), le_max_right (r₁ x) (r₂ x)]) h1γ.le).trans
    ((Real.mul_rpow zero_le_two (le_trans (hnn₁ x) (le_max_left _ _))).trans_le
      (mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg zero_le_two _)))
private theorem sum_mem_kktCone {ι : Type*} {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} (hγ : -1 < γ) (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, f i ∈ kktCone μ₀ γ T) : (fun x ↦ ∑ i ∈ s, f i x) ∈ kktCone μ₀ γ T := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f (· ∈ kktCone μ₀ γ T)
    (fun _ _ ↦ add_mem_kktCone hγ) (zero_mem_kktCone hγ) hf
private theorem feasibleSection_subset_kktCone {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {p : X → ℝ} (hp : p ∈ feasibleSection μ₀ γ T τ) :
    p ∈ kktCone μ₀ γ T :=
  let hp_mem := mem_feasibleSection_iff.mp hp; let hp_cone := mem_positiveCone_iff.mp hp_mem.1
  ⟨hp_cone.1, hp_cone.2.1, hp_cone.2.2.2, hp_mem.2.2.1⟩
private theorem kkt_epigraph_convex {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (hT : Measurable T)
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (IStar : ℝ) :
    let sgn : ℝ := if 0 < γ then 1 else -1
    Convex ℝ { z : ℝ × ℝ × (Fin m → ℝ) | ∃ r ∈ kktCone μ₀ γ T,
      sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar < z.1 ∧
        (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 } := by
  intro sgn ⟨u₁, w₁, v₁⟩ ⟨r₁, hr₁, hu₁, hw₁, hv₁⟩ ⟨u₂, w₂, v₂⟩ ⟨r₂, hr₂, hu₂, hw₂, hv₂⟩
    a b ha hb hab
  dsimp only at hu₁ hw₁ hv₁ hu₂ hw₂ hv₂
  have hr_cone := add_mem_kktCone hγ_gt (smul_mem_kktCone ha hr₁) (smul_mem_kktCone hb hr₂)
  refine ⟨a • r₁ + b • r₂, hr_cone, ?_, ?_, ?_⟩
  · have hrhs_int : Integrable (fun x ↦ a * (r₁ x) ^ (1 + γ) + b * (r₂ x) ^ (1 + γ)) μ₀ :=
      (hr₁.2.2.1.const_mul a).add (hr₂.2.2.1.const_mul b)
    have hpow_conv : sgn * ∫ x, ((a • r₁ + b • r₂) x) ^ (1 + γ) ∂μ₀ ≤
        a * (sgn * ∫ x, (r₁ x) ^ (1 + γ) ∂μ₀) + b * (sgn * ∫ x, (r₂ x) ^ (1 + γ) ∂μ₀) := by
      rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
      · have hsgn : sgn = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)
        have hint := integral_mono hrhs_int hr_cone.2.2.1 fun x ↦
          (Real.strictConcaveOn_rpow (p := 1 + γ) (by linarith) (by linarith)).concaveOn.2
            (hr₁.1 x) (hr₂.1 x) ha hb hab
        rw [hsgn]; rw [integral_add (hr₁.2.2.1.const_mul a) (hr₂.2.2.1.const_mul b),
          integral_const_mul, integral_const_mul] at hint; linarith
      · have hsgn : sgn = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
        have hint := integral_mono hr_cone.2.2.1 hrhs_int fun x ↦
          (strictConvexOn_rpow (p := 1 + γ) (by linarith)).convexOn.2
            (hr₁.1 x) (hr₂.1 x) ha hb hab
        rw [hsgn]; rw [integral_add (hr₁.2.2.1.const_mul a) (hr₂.2.2.1.const_mul b),
          integral_const_mul, integral_const_mul] at hint; linarith
    have hI : IStar = a * IStar + b * IStar := by rw [← add_mul, hab, one_mul]
    change sgn * (∫ x, ((a • r₁ + b • r₂) x) ^ (1 + γ) ∂μ₀) - IStar < a * u₁ + b * u₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left hu₁ ha_pos, mul_le_mul_of_nonneg_left hu₂.le hb]
  · change (∫ x, (a * r₁ x + b * r₂ x) ∂μ₀) - 1 = a * w₁ + b * w₂
    rw [integral_add (hr₁.2.1.const_mul a) (hr₂.2.1.const_mul b), integral_const_mul,
      integral_const_mul, show ∫ x, r₁ x ∂μ₀ = w₁ + 1 by linarith,
      show ∫ x, r₂ x ∂μ₀ = w₂ + 1 by linarith]; linear_combination hab
  · ext j
    have h1 := integrable_stat_mul_of_abs hT hr₁.1 hr₁.2.1 hr₁.2.2.2 j
    have h2 := integrable_stat_mul_of_abs hT hr₂.1 hr₂.2.1 hr₂.2.2.2 j
    change (∫ x, T x j * (a • r₁ + b • r₂) x ∂μ₀) - τ j = a * v₁ j + b * v₂ j
    rw [show (fun x ↦ T x j * (a • r₁ + b • r₂) x) =
        fun x ↦ a * (T x j * r₁ x) + b * (T x j * r₂ x) by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul,
      show ∫ x, T x j * r₁ x ∂μ₀ = v₁ j + τ j by linarith [congr_fun hv₁ j],
      show ∫ x, T x j * r₂ x ∂μ₀ = v₂ j + τ j by linarith [congr_fun hv₂ j]]
    linear_combination (τ j) * hab
private theorem kkt_epigraph_interior_nonempty {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (hT : Measurable T) (hγ_gt : -1 < γ)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (feasibleSection μ₀ γ T τ').Nonempty }) (IStar : ℝ) :
    let sgn : ℝ := if 0 < γ then 1 else -1
    ∃ (u₀ w_rad v_rad : ℝ), 0 < w_rad ∧ 0 < v_rad ∧
      (Set.Ioi u₀ ×ˢ (Set.Ioo (-w_rad) w_rad ×ˢ Metric.ball (0 : Fin m → ℝ) v_rad)) ⊆
        { z : ℝ × ℝ × (Fin m → ℝ) | ∃ r ∈ kktCone μ₀ γ T,
          sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar < z.1 ∧
            (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 } := by
  intro sgn; have h1γ : 0 < 1 + γ := by linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hSlater)
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let shift : Option (Fin m × Bool) → Fin m → ℝ
    | none => 0 | some (j, true) => Pi.single j δ | some (j, false) => -Pi.single j δ
  have hmem : ∀ i, (feasibleSection μ₀ γ T (τ + shift i)).Nonempty := fun i ↦ by
    apply (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    rw [Metric.mem_closedBall, dist_pi_le_iff hδ.le]; intro k; cases i with
    | none => simp [shift, hδ.le]
    | some jb =>
      rcases jb with ⟨j, _ | _⟩ <;> by_cases hkj : k = j <;>
        simp [shift, hkj, abs_of_pos hδ, hδ.le]
  let pV : Option (Fin m × Bool) → (X → ℝ) := fun i ↦ (hmem i).choose
  have hpV : ∀ i, pV i ∈ feasibleSection μ₀ γ T (τ + shift i) := fun i ↦ (hmem i).choose_spec
  let S : X → ℝ := fun x ↦ ∑ i, pV i x
  have hS_cone : S ∈ kktCone μ₀ γ T :=
    sum_mem_kktCone hγ_gt Finset.univ fun i _ ↦ feasibleSection_subset_kktCone (hpV i)
  let MPow : ℝ := ∫ x, (S x) ^ (1 + γ) ∂μ₀
  have hMPow_nn : 0 ≤ MPow := integral_nonneg fun x ↦ Real.rpow_nonneg (hS_cone.1 x) (1 + γ)
  let M : ℝ := (m : ℝ) + 1; have hM_pos : 0 < M := by positivity
  let u₀ : ℝ := 2 ^ (1 + γ) * MPow - IStar + 1
  let w_rad : ℝ := min (1 / 2) (δ / (8 * (M * (‖τ‖ + 1))))
  have hw_rad : 0 < w_rad := lt_min (by norm_num) (div_pos hδ (by positivity))
  refine ⟨u₀, w_rad, δ / (8 * M), hw_rad, div_pos hδ (by positivity), ?_⟩
  rintro ⟨u, w, v⟩ ⟨hu, hw, hv⟩
  let s : ℝ := 1 + w; have hw_abs : |w| < w_rad := abs_lt.mpr hw
  have hw_half : |w| < 1 / 2 := hw_abs.trans_le (min_le_left _ _)
  have hs_gt : 1 / 2 < s := by linarith [(abs_lt.mp hw_half).1]
  have hs_lt : s < 2 := by linarith [(abs_lt.mp hw_half).2]
  have hs_pos : 0 < s := by linarith
  let y : Fin m → ℝ := fun j ↦ (v j - w * τ j) / s
  have hy_bound : ∀ j, |y j| < δ / M := fun j ↦ by
    have hvj : |v j| < δ / (8 * M) := by
      simpa [Real.dist_eq] using (dist_le_pi_dist v 0 j).trans_lt (Metric.mem_ball.mp hv)
    have hwτ : |w * τ j| < δ / (8 * M) := by
      have hw_b : |w| < δ / (8 * (M * (‖τ‖ + 1))) := hw_abs.trans_le (min_le_right _ _)
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm τ j).trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg w)).trans_lt ((mul_lt_mul_of_pos_right hw_b (by positivity)).trans_eq
          (by field_simp [hM_pos.ne']))
    have h84 : δ / (8 * M) + δ / (8 * M) = δ / (4 * M) := by field_simp [hM_pos.ne']; ring
    have hnum : |v j - w * τ j| < δ / (4 * M) := (abs_sub _ _).trans_lt (by linarith)
    dsimp [y]; rw [abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
    exact hnum.trans ((show δ / (4 * M) < δ / M * (1 / 2) by
      field_simp [hM_pos.ne']; linarith).trans_le
      (mul_le_mul_of_nonneg_left hs_gt.le (by positivity)))
  let wt : Option (Fin m × Bool) → ℝ
    | none => 1 - ∑ j : Fin m, |y j| / δ
    | some (j, true) => (|y j| + y j) / (2 * δ) | some (j, false) => (|y j| - y j) / (2 * δ)
  have hwt_nn : ∀ i, 0 ≤ wt i := fun i ↦ by
    cases i with
    | none =>
      have hsum_le : ∑ j : Fin m, |y j| / δ ≤ 1 :=
        (Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (hy_bound j).le hδ.le).trans
          ((show (∑ _ : Fin m, (δ / M) / δ) = (m : ℝ) / M by simp; field_simp [hδ.ne']).trans_le
            ((div_le_one hM_pos).mpr (by dsimp [M]; linarith)))
      dsimp [wt]; linarith
    | some jb =>
      rcases jb with ⟨j, _ | _⟩ <;>
        exact div_nonneg (by linarith [le_abs_self (y j), neg_le_abs (y j)]) (by positivity)
  have hwt_sum : ∑ i, wt i = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    have hp : ∀ j, wt (some (j, true)) + wt (some (j, false)) = |y j| / δ :=
      fun _ ↦ by dsimp [wt]; ring
    simp_rw [hp]; dsimp [wt]; ring
  have hwt_le1 : ∀ i, wt i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun i' _ ↦ hwt_nn i') (Finset.mem_univ i)).trans_eq hwt_sum
  have hwt_mom : ∀ k : Fin m, ∑ i, wt i * (τ + shift i) k = τ k + y k := fun k ↦ by
    have hsplit : (∑ i, wt i * (τ + shift i) k) = (∑ i, wt i) * τ k + ∑ i, wt i * shift i k := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring
    rw [hsplit, hwt_sum, one_mul]; congr 1
    rw [Fintype.sum_option, Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    have hp : ∀ j, wt (some (j, true)) * shift (some (j, true)) k +
        wt (some (j, false)) * shift (some (j, false)) k =
          (y j / δ) * (Pi.single j δ : Fin m → ℝ) k := fun _ ↦ by dsimp [wt, shift]; ring
    simp_rw [hp]; dsimp [shift]
    simp only [mul_zero, zero_add, Pi.single_apply, mul_ite, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, div_mul_cancel₀ _ hδ.ne']
  let P : X → ℝ := fun x ↦ ∑ i, wt i * pV i x
  have hP_cone : P ∈ kktCone μ₀ γ T := sum_mem_kktCone hγ_gt Finset.univ fun i _ ↦
    smul_mem_kktCone (hwt_nn i) (feasibleSection_subset_kktCone (hpV i))
  have hP_pow_le : ∫ x, (P x) ^ (1 + γ) ∂μ₀ ≤ MPow :=
    integral_mono hP_cone.2.2.1 hS_cone.2.2.1 fun x ↦ Real.rpow_le_rpow (hP_cone.1 x)
      (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left
        ((mem_positiveCone_iff.mp (mem_feasibleSection_iff.mp (hpV i)).1).1 x) (hwt_le1 i)) h1γ.le
  let r : X → ℝ := s • P
  refine ⟨r, smul_mem_kktCone hs_pos.le hP_cone, ?_, ?_, ?_⟩
  · have hr_pow : ∫ x, (r x) ^ (1 + γ) ∂μ₀ = s ^ (1 + γ) * ∫ x, (P x) ^ (1 + γ) ∂μ₀ := by
      rw [show (fun x ↦ (r x) ^ (1 + γ)) = fun x ↦ s ^ (1 + γ) * (P x) ^ (1 + γ) from
        funext fun x ↦ Real.mul_rpow hs_pos.le (hP_cone.1 x), integral_const_mul]
    have hP_nn : 0 ≤ ∫ x, (P x) ^ (1 + γ) ∂μ₀ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (hP_cone.1 x) (1 + γ)
    have hr_nn : 0 ≤ ∫ x, (r x) ^ (1 + γ) ∂μ₀ :=
      hr_pow ▸ mul_nonneg (Real.rpow_nonneg hs_pos.le _) hP_nn
    have hsgn_le : sgn * ∫ x, (r x) ^ (1 + γ) ∂μ₀ ≤ 2 ^ (1 + γ) * MPow := by
      dsimp [sgn]; split_ifs
      · rw [one_mul, hr_pow]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le hs_lt.le h1γ.le)
          hP_nn).trans (mul_le_mul_of_nonneg_left hP_pow_le (Real.rpow_nonneg zero_le_two _))
      · exact (by linarith : -1 * ∫ x, (r x) ^ (1 + γ) ∂μ₀ ≤ 0).trans
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) hMPow_nn)
    change sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar < u
    have hu' : u₀ < u := hu; dsimp [u₀] at hu'; linarith
  · have hP_mass : ∫ x, P x ∂μ₀ = 1 := by
      dsimp [P]; rw [integral_finsetSum Finset.univ fun i _ ↦
        ((mem_positiveCone_iff.mp (mem_feasibleSection_iff.mp (hpV i)).1).2.1).const_mul _]
      have hterm : ∀ i, ∫ x, wt i * pV i x ∂μ₀ = wt i := fun i ↦ by
        rw [integral_const_mul, (mem_feasibleSection_iff.mp (hpV i)).2.1, mul_one]
      simp_rw [hterm]; exact hwt_sum
    change (∫ x, s * P x ∂μ₀) - 1 = w; rw [integral_const_mul, hP_mass, mul_one]; dsimp [s]; ring
  · ext k
    have hP_mom : ∫ x, T x k * P x ∂μ₀ = τ k + y k := by
      rw [show (fun x ↦ T x k * P x) = fun x ↦ ∑ i, wt i * (T x k * pV i x) by
          ext x; dsimp [P]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦ ?_]
      · have hterm : ∀ i, ∫ x, wt i * (T x k * pV i x) ∂μ₀ = wt i * (τ + shift i) k := fun i ↦ by
          rw [integral_const_mul, congr_fun (mem_feasibleSection_iff.mp (hpV i)).2.2.2 k]
        simp_rw [hterm]; exact hwt_mom k
      · have hp_f := mem_feasibleSection_iff.mp (hpV i)
        have hp_c := mem_positiveCone_iff.mp hp_f.1
        exact (integrable_stat_mul_of_abs hT hp_c.1 hp_c.2.1 hp_f.2.2.1 k).const_mul _
    change (∫ x, T x k * r x ∂μ₀) - τ k = v k
    rw [show (fun x ↦ T x k * r x) = fun x ↦ s * (T x k * P x) from
        funext fun _ ↦ by dsimp [r]; ring, integral_const_mul, hP_mom]; dsimp [y]
    rw [mul_add, mul_div_cancel₀ _ hs_pos.ne']; dsimp [s]; ring
private theorem kkt_lagrange_multipliers {μ₀ : Measure X} {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {pStar : X → ℝ}
    (hT : Measurable T) (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (feasibleSection μ₀ γ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F)) :
    let sgn : ℝ := if 0 < γ then 1 else -1
    ∃ (A₀ : ℝ) (B₀ : Fin m → ℝ), ∀ r ∈ kktCone μ₀ γ T,
      ∫ x, (sgn * (pStar x) ^ (1 + γ) - (A₀ + ∑ j, B₀ j * T x j) * pStar x) ∂μ₀ ≤
        ∫ x, (sgn * (r x) ^ (1 + γ) - (A₀ + ∑ j, B₀ j * T x j) * r x) ∂μ₀ := by
  intro sgn; have hpStar_feas := (mem_argmaxSet_iff.mp hpStar).1
  have hpStar_mem := mem_feasibleSection_iff.mp hpStar_feas
  let IStar : ℝ := sgn * ∫ x, (pStar x) ^ (1 + γ) ∂μ₀
  let K : Set (ℝ × ℝ × (Fin m → ℝ)) :=
    { z | ∃ r ∈ kktCone μ₀ γ T, sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar < z.1 ∧
      (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 }
  obtain ⟨u₀, w_rad, v_rad, hw_rad, hv_rad, hU_sub⟩ :=
    kkt_epigraph_interior_nonempty hT hγ_gt hSlater IStar
  have hK_int : (interior K).Nonempty := Set.Nonempty.mono
    (interior_maximal hU_sub (isOpen_Ioi.prod (isOpen_Ioo.prod Metric.isOpen_ball)))
    ⟨(u₀ + 1, 0, 0), by simp [hw_rad, hv_rad]⟩
  have h0_not_K : (0 : ℝ × ℝ × (Fin m → ℝ)) ∉ K := by
    rintro ⟨r, hr, hu, hw, hv⟩
    change sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar < 0 at hu
    have hr_mass : ∫ x, r x ∂μ₀ = 1 := sub_eq_zero.mp hw
    have hr_feas : r ∈ feasibleSection μ₀ γ T τ := mem_feasibleSection_iff.mpr
      ⟨mem_positiveCone_iff.mpr ⟨hr.1, hr.2.1, hr_mass ▸ one_pos, hr.2.2.1⟩,
        hr_mass, hr.2.2.2, funext fun j ↦ sub_eq_zero.mp (congr_fun hv j)⟩
    have hmax := (mem_argmaxSet_iff.mp hpStar).2 r hr_feas
    rw [sectionEntropy_def, sectionEntropy_def] at hmax
    have hIr := integral_rpow_pos_of_mem_positiveCone hγ_gt (mem_feasibleSection_iff.mp hr_feas).1
    have hIp := integral_rpow_pos_of_mem_positiveCone hγ_gt hpStar_mem.1
    rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
    · have hle := ((isAdmissibleTransform_iff.mp hF).2 ⟨hγ_gt, hneg⟩).le_iff_le hIr hIp |>.mp hmax
      dsimp [IStar, sgn] at hu; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)] at hu
      linarith
    · have hle := ((isAdmissibleTransform_iff.mp hF).1 hpos).le_iff_ge hIr hIp |>.mp hmax
      dsimp [IStar, sgn] at hu; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hu; linarith
  obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (kkt_epigraph_convex hT hγ_gt hγ_ne IStar) (fun h ↦ h0_not_K (interior_subset h)) hK_int
  let η : ℝ := f (1, 0, 0); let α : ℝ := f (0, 1, 0)
  let β : Fin m → ℝ := fun j ↦ f (0, 0, Pi.single j 1)
  have hf_decomp : ∀ (u w : ℝ) (v : Fin m → ℝ),
      f (u, w, v) = η * u + α * w + ∑ j, β j * v j := fun u w v ↦ by
    have hsplit : ((u, w, v) : ℝ × ℝ × (Fin m → ℝ)) =
        u • (1, 0, 0) + w • (0, 1, 0) + ∑ j : Fin m, v j • (0, 0, Pi.single j (1 : ℝ)) := by
      ext k
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp [Prod.snd_sum, Pi.single_apply]
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul]; dsimp [η, α, β]; ring_nf; ac_rfl
  have hf_le0 : ∀ z ∈ K, f z ≤ 0 := fun z hz ↦ by simpa only [map_zero] using hf_le z hz
  have hη_le : η ≤ 0 := by
    have h := hf_le0 (1, 0, 0) ⟨pStar, feasibleSection_subset_kktCone hpStar_feas,
      by dsimp [IStar]; linarith, sub_eq_zero.mpr hpStar_mem.2.1,
      funext fun j ↦ sub_eq_zero.mpr (congr_fun hpStar_mem.2.2.2 j)⟩
    rw [hf_decomp] at h; simpa using h
  have hη_ne : η ≠ 0 := by
    intro hη0
    have hsymm : ∀ (w : ℝ) (v : Fin m → ℝ), |w| < w_rad → v ∈ Metric.ball 0 v_rad →
        α * w + ∑ j, β j * v j = 0 := fun w v hw hv ↦ by
      have hw1 : w ∈ Set.Ioo (-w_rad) w_rad := abs_lt.mp hw
      have hw2 : -w ∈ Set.Ioo (-w_rad) w_rad := ⟨by linarith [hw1.2], by linarith [hw1.1]⟩
      have hv2 : -v ∈ Metric.ball (0 : Fin m → ℝ) v_rad := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg]
        simpa [Metric.mem_ball, dist_zero_right] using hv
      have h1 := hf_le0 (u₀ + 1, w, v) (hU_sub ⟨by change u₀ < u₀ + 1; linarith, hw1, hv⟩)
      have h2 := hf_le0 (u₀ + 1, -w, -v) (hU_sub ⟨by change u₀ < u₀ + 1; linarith, hw2, hv2⟩)
      rw [hf_decomp, hη0, zero_mul, zero_add] at h1 h2
      rw [show (∑ j, β j * (-v) j) = -∑ j, β j * v j by
        simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]] at h2; linarith
    have hα0 : α = 0 := by
      have h := hsymm (w_rad / 2) 0 (by rw [abs_of_pos (half_pos hw_rad)]; linarith)
        (Metric.mem_ball_self hv_rad)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h; nlinarith
    have hβ0 : ∀ j : Fin m, β j = 0 := fun j ↦ by
      have hv_mem : Pi.single j (v_rad / 2) ∈ Metric.ball (0 : Fin m → ℝ) v_rad := by
        rw [Metric.mem_ball, dist_pi_lt_iff hv_rad]; intro k; by_cases hkj : k = j
        · subst hkj; rw [Pi.single_eq_same, Pi.zero_apply, Real.dist_eq, sub_zero,
            abs_of_pos (half_pos hv_rad)]; exact half_lt_self hv_rad
        · simp [Pi.single_eq_of_ne hkj, hv_rad]
      have h := hsymm 0 (Pi.single j (v_rad / 2)) (by simpa using hw_rad) hv_mem
      rw [hα0, zero_mul, zero_add] at h
      simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h; nlinarith
    apply hf_ne; apply DFunLike.ext; rintro ⟨u, w, v⟩; rw [hf_decomp, hη0, hα0]; simp [hβ0]
  have hc_pos : 0 < -η := neg_pos.mpr (lt_of_le_of_ne hη_le hη_ne)
  let A₀ : ℝ := α / (-η); let B₀ : Fin m → ℝ := fun j ↦ β j / (-η)
  have hsub_eval : ∀ q ∈ kktCone μ₀ γ T,
      ∫ x, (sgn * (q x) ^ (1 + γ) - (A₀ + ∑ j, B₀ j * T x j) * q x) ∂μ₀ =
        sgn * (∫ x, (q x) ^ (1 + γ) ∂μ₀) -
          (A₀ * (∫ x, q x ∂μ₀) + ∑ j, B₀ j * ∫ x, T x j * q x ∂μ₀) := fun q hq ↦ by
    obtain ⟨hq_int, hq_val⟩ := integrable_and_integral_affine_mul hT hq.1 hq.2.1 hq.2.2.2 A₀ B₀
    trans (∫ x, sgn * (q x) ^ (1 + γ) ∂μ₀) - ∫ x, (A₀ + ∑ j, B₀ j * T x j) * q x ∂μ₀
    · exact integral_sub (hq.2.2.1.const_mul sgn) hq_int
    · rw [integral_const_mul, hq_val]
  refine ⟨A₀, B₀, fun r hr ↦ ?_⟩
  have hineq : A₀ * (∫ x, r x ∂μ₀ - 1) + ∑ j, B₀ j * ((∫ x, T x j * r x ∂μ₀) - τ j) ≤
      sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar := by
    refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
    let u := sgn * (∫ x, (r x) ^ (1 + γ) ∂μ₀) - IStar + δ'
    have hf_z := hf_le0 (u, (∫ x, r x ∂μ₀) - 1, fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j)
      ⟨r, hr, by dsimp [u]; linarith, rfl, rfl⟩
    rw [hf_decomp] at hf_z
    have hdiv := (div_le_iff₀ hc_pos).mpr
      (show α * (∫ x, r x ∂μ₀ - 1) + ∑ j, β j * (∫ x, T x j * r x ∂μ₀ - τ j) ≤ u * (-η) by linarith)
    rwa [show (α * (∫ x, r x ∂μ₀ - 1) + ∑ j, β j * (∫ x, T x j * r x ∂μ₀ - τ j)) / (-η) =
        A₀ * (∫ x, r x ∂μ₀ - 1) + ∑ j, B₀ j * (∫ x, T x j * r x ∂μ₀ - τ j) by
      rw [add_div, div_mul_eq_mul_div, Finset.sum_div]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (div_mul_eq_mul_div _ _ _).symm)] at hdiv
  rw [hsub_eval pStar (feasibleSection_subset_kktCone hpStar_feas), hsub_eval r hr,
    hpStar_mem.2.1, mul_one,
    show (∑ j, B₀ j * ∫ x, T x j * pStar x ∂μ₀) = ∑ j, B₀ j * τ j from
      Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun hpStar_mem.2.2.2 j]]
  have hdiff_sum : (∑ j, B₀ j * ((∫ x, T x j * r x ∂μ₀) - τ j)) =
      (∑ j, B₀ j * ∫ x, T x j * r x ∂μ₀) - ∑ j, B₀ j * τ j := by
    simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
  dsimp [IStar] at hineq; linarith

/-- Infinite-dimensional Karush–Kuhn–Tucker necessity under Slater's interior moment condition: on
any `σ`-finite `(X, μ₀)`, any maximizer `pStar` of a `γ`-admissible projective entropy over
`feasibleSection μ₀ γ T τ` (`-1 < γ`, `γ ≠ 0`) equals `qExpDensity γ T a lam` `μ₀`-a.e., with
`μ₀`-a.e. positive bracket when `γ < 0`. -/
theorem exists_qExpDensity_ae_of_mem_argmaxSet {μ₀ : Measure X} [SigmaFinite μ₀] {γ : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {F : ℝ → ℝ} {pStar : X → ℝ} (hT : Measurable T)
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hF : IsAdmissibleTransform γ F)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (feasibleSection μ₀ γ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (feasibleSection μ₀ γ T τ) (sectionEntropy μ₀ γ F)) :
    ∃ (a : ℝ) (lam : Fin m → ℝ), pStar =ᵐ[μ₀] qExpDensity γ T a lam ∧
      (γ < 0 → ∀ᵐ x ∂μ₀, 0 < a + ∑ j, lam j * T x j) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hpStar_cone := feasibleSection_subset_kktCone (mem_argmaxSet_iff.mp hpStar).1
  let sgn : ℝ := if 0 < γ then 1 else -1
  obtain ⟨A₀, B₀, hmin⟩ := kkt_lagrange_multipliers hT hγ_gt hγ_ne hF hSlater hpStar
  let L₀ : X → ℝ := fun x ↦ A₀ + ∑ j, B₀ j * T x j
  let ψ : X → ℝ → ℝ := fun x c ↦ sgn * c ^ (1 + γ) - L₀ x * c
  have hψ_int : ∀ r ∈ kktCone μ₀ γ T, Integrable (fun x ↦ ψ x (r x)) μ₀ := fun r hr ↦
    (hr.2.2.1.const_mul sgn).sub
      (integrable_and_integral_affine_mul hT hr.1 hr.2.1 hr.2.2.2 A₀ B₀).1
  have hTj_abs_meas : ∀ j : Fin m, Measurable fun x ↦ |T x j| :=
    fun j ↦ continuous_abs.measurable.comp (measurable_pi_iff.mp hT j)
  let E : ℕ → Set X := fun k ↦ spanningSets μ₀ k ∩ ⋂ j : Fin m, { x : X | |T x j| ≤ (k : ℝ) }
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ (measurableSet_spanningSets μ₀ k).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hTj_abs_meas j) measurable_const)
  have hE_fin : ∀ k, μ₀ (E k) < ⊤ := fun k ↦
    (measure_mono Set.inter_subset_left).trans_lt (measure_spanningSets_lt_top μ₀ k)
  have hE_univ : ⋃ k : ℕ, E k = Set.univ := by
    ext x; simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]; obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖T x‖
    exact ⟨max (spanningSetsIndex μ₀ x) k₂, mem_spanningSets_of_index_le μ₀ x (le_max_left _ _),
      fun j ↦ (norm_le_pi_norm (T x) j).trans (hk₂.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩
  have hpiece_cone : ∀ (k : ℕ) (S : Set X), MeasurableSet S → S ⊆ E k → ∀ c : ℝ, 0 ≤ c →
      (S.indicator (fun _ ↦ c) + Sᶜ.indicator pStar) ∈ kktCone μ₀ γ T := by
    intro k S hS_meas hS_sub c hc
    let r := S.indicator (fun _ ↦ c) + Sᶜ.indicator pStar
    have hμS : μ₀ S < ⊤ := (measure_mono hS_sub).trans_lt (hE_fin k)
    refine ⟨fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hc, hpStar_cone.1 x],
      ((integrableOn_const hμS.ne).integrable_indicator hS_meas).add
        (hpStar_cone.2.1.indicator hS_meas.compl),
      (show (fun x ↦ (r x) ^ (1 + γ)) = S.indicator (fun _ ↦ c ^ (1 + γ)) +
          Sᶜ.indicator (fun x ↦ (pStar x) ^ (1 + γ)) by
        ext x; by_cases hx : x ∈ S <;> simp [r, hx]) ▸
        ((integrableOn_const hμS.ne).integrable_indicator hS_meas).add
          (hpStar_cone.2.2.1.indicator hS_meas.compl), fun j ↦ ?_⟩
    rw [show (fun x ↦ |T x j| * r x) =
        S.indicator (fun x ↦ |T x j| * c) + Sᶜ.indicator (fun x ↦ |T x j| * pStar x) by
      ext x; by_cases hx : x ∈ S <;> simp [r, hx]]
    refine Integrable.add ?_ ((hpStar_cone.2.2.2 j).indicator hS_meas.compl)
    refine ((integrableOn_const (C := (k : ℝ) * c) hμS.ne).integrable_indicator hS_meas).mono'
      ((((hTj_abs_meas j).mul_const c).indicator hS_meas).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hc)]
      exact mul_le_mul_of_nonneg_right (Set.mem_iInter.mp (hS_sub hx).2 j) hc
    · simp [hx]
  have hae_rat : ∀ q : ℚ, ∀ᵐ x ∂μ₀, (0 : ℝ) ≤ (q : ℝ) → ψ x (pStar x) ≤ ψ x (q : ℝ) := fun q ↦ by
    by_cases hq : (0 : ℝ) ≤ (q : ℝ)
    · suffices h0 : 0 ≤ᵐ[μ₀] fun x ↦ ψ x (q : ℝ) - ψ x (pStar x) by
        filter_upwards [h0] with x hx _ using sub_nonneg.mp hx
      let g : X → ℝ := fun x ↦ ψ x (q : ℝ) - ψ x (pStar x)
      have hk_ae : ∀ k : ℕ, 0 ≤ᵐ[μ₀.restrict (E k)] g := fun k ↦ by
        have hIntOn : IntegrableOn g (E k) μ₀ := by
          rw [← integrable_indicator_iff (hE_meas k)]
          let r := (E k).indicator (fun _ ↦ (q : ℝ)) + (E k)ᶜ.indicator pStar
          exact ((hψ_int r (hpiece_cone k (E k) (hE_meas k) Set.Subset.rfl (q : ℝ) hq)).sub
            (hψ_int pStar hpStar_cone)).congr
            (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E k <;> simp [r, g, hx])
        refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter hIntOn fun s hs _ ↦ ?_
        let S := s ∩ E k; have hS_meas := hs.inter (hE_meas k)
        let r := S.indicator (fun _ ↦ (q : ℝ)) + Sᶜ.indicator pStar
        have hr_cone := hpiece_cone k S hS_meas Set.inter_subset_right (q : ℝ) hq
        have hdiff_nn : 0 ≤ ∫ x, (ψ x (r x) - ψ x (pStar x)) ∂μ₀ := by
          rw [show ∫ x, (ψ x (r x) - ψ x (pStar x)) ∂μ₀ =
            (∫ x, ψ x (r x) ∂μ₀) - ∫ x, ψ x (pStar x) ∂μ₀ from
            integral_sub (hψ_int r hr_cone) (hψ_int pStar hpStar_cone)]
          exact sub_nonneg.mpr (hmin r hr_cone)
        rwa [show (fun x ↦ ψ x (r x) - ψ x (pStar x)) = S.indicator g by
          ext x; by_cases hx : x ∈ S <;> simp [r, g, hx], integral_indicator hS_meas] at hdiff_nn
      rw [EventuallyLE, ae_iff]; change μ₀ { x : X | ¬ (0 : ℝ) ≤ g x } = 0
      rw [show { x : X | ¬ (0 : ℝ) ≤ g x } = ⋃ k : ℕ, ({ x : X | ¬ (0 : ℝ) ≤ g x } ∩ E k) by
        rw [← Set.inter_iUnion, hE_univ, Set.inter_univ]]
      exact measure_iUnion_null fun k ↦ by
        have hk0 : (μ₀.restrict (E k)) { x : X | ¬ (0 : ℝ) ≤ g x } = 0 := ae_iff.mp (hk_ae k)
        rwa [Measure.restrict_apply' (hE_meas k)] at hk0
    · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  have hae_all : ∀ᵐ x ∂μ₀, ∀ c : ℝ, 0 ≤ c → ψ x (pStar x) ≤ ψ x c := by
    filter_upwards [ae_all_iff.mpr hae_rat] with x hx c hc
    have hcont : Continuous (ψ x) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1γ.le)).sub
        (continuous_const.mul continuous_id)
    have hq_seq : ∀ n : ℕ, ∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < c + 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_rat_btwn (lt_add_of_pos_right c (by positivity))
    let qn : ℕ → ℚ := fun n ↦ (hq_seq n).choose
    have hqn_tendsto : Tendsto (fun n : ℕ ↦ (qn n : ℝ)) atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using
          (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ (hq_seq n).choose_spec.1.le) (fun n ↦ (hq_seq n).choose_spec.2.le)
    exact ge_of_tendsto' ((hcont.tendsto c).comp hqn_tendsto)
      fun n ↦ hx (qn n) (hc.trans (hq_seq n).choose_spec.1.le)
  let a : ℝ := sgn * A₀ / (1 + γ); let lam : Fin m → ℝ := fun j ↦ sgn * B₀ j / (1 + γ)
  have hL_rel : ∀ x, (1 + γ) * (a + ∑ j, lam j * T x j) = sgn * L₀ x := fun x ↦ by
    dsimp [a, lam, L₀]; rw [mul_add, mul_div_cancel₀ _ h1γ.ne', Finset.mul_sum, mul_add,
      Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [h1γ.ne']
  have hpt_pos : ∀ {p L : ℝ}, 0 ≤ p → 0 < L → sgn * p ^ (1 + γ) - sgn * (1 + γ) * L * p ≤
        sgn * (L ^ (1 / γ)) ^ (1 + γ) - sgn * (1 + γ) * L * (L ^ (1 / γ)) → p = L ^ (1 / γ) := by
    intro p L hp hL hineq; let c₀ := L ^ (1 / γ)
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hL (1 / γ)
    have hc₀_rpow : c₀ ^ γ = L := by
      dsimp [c₀]; rw [← Real.rpow_mul hL.le, one_div_mul_cancel hγ_ne, Real.rpow_one]
    have hc₀_split : c₀ ^ (1 + γ) = c₀ ^ γ * c₀ := by
      rw [Real.rpow_add hc₀_pos, Real.rpow_one, mul_comm]
    change sgn * p ^ (1 + γ) - sgn * (1 + γ) * L * p ≤
      sgn * c₀ ^ (1 + γ) - sgn * (1 + γ) * L * c₀ at hineq
    rw [← hc₀_rpow] at hineq; rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
    · rw [show sgn = -1 from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)] at hineq
      have htan := rpow_tangent_neg_pair hγ_gt hneg hc₀_pos hp
      exact htan.2.mp (by linarith [htan.1, show (1 + γ) * c₀ ^ γ * (p - c₀) =
        (1 + γ) * c₀ ^ γ * p - (1 + γ) * (c₀ ^ γ * c₀) by ring])
    · rw [show sgn = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hineq
      have htan := rpow_tangent_pos_pair hpos hc₀_pos.le hp
      exact htan.2.mp (by linarith [htan.1, show (1 + γ) * c₀ ^ γ * (p - c₀) =
        (1 + γ) * c₀ ^ γ * p - (1 + γ) * (c₀ ^ γ * c₀) by ring])
  have hL0_eq : ∀ x, L₀ x = sgn * (1 + γ) * (a + ∑ j, lam j * T x j) := fun x ↦ by
    have h := hL_rel x; dsimp [sgn] at h ⊢; split_ifs at h ⊢ <;> linarith
  rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
  · have hsgn : sgn = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)
    have hae_pos : ∀ᵐ x ∂μ₀, 0 < a + ∑ j, lam j * T x j := by
      filter_upwards [hae_all] with x hx
      let L := a + ∑ j, lam j * T x j; by_contra hnot_pos
      have hL_le : L ≤ 0 := le_of_not_gt hnot_pos
      let M : ℝ := (pStar x) ^ (1 + γ) - (1 + γ) * L * pStar x
      let c : ℝ := (max M 0 + 1) ^ (1 / (1 + γ))
      have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
      have hc_pow : c ^ (1 + γ) = max M 0 + 1 := by
        dsimp [c]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1γ.ne', Real.rpow_one]
      have hineq := hx c hc_nn; dsimp [ψ] at hineq; rw [hL0_eq x, hsgn] at hineq
      have hterm_nn : 0 ≤ -(1 + γ) * L * c :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hL_le) hc_nn
      linarith [le_max_left M 0, show (1 + γ) * (a + ∑ j, lam j * T x j) = (1 + γ) * L from rfl]
    refine ⟨a, lam, ?_, fun _ ↦ hae_pos⟩
    filter_upwards [hae_all, hae_pos] with x hx hL_pos
    rw [qExpDensity_of_neg T a lam x hneg]
    have hineq := hx ((a + ∑ j, lam j * T x j) ^ (1 / γ)) (Real.rpow_nonneg hL_pos.le _)
    dsimp [ψ] at hineq; rw [hL0_eq x] at hineq; exact hpt_pos (hpStar_cone.1 x) hL_pos hineq
  · have hsgn : sgn = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
    refine ⟨a, lam, ?_, fun hneg ↦ absurd hpos (not_lt_of_gt hneg)⟩
    filter_upwards [hae_all] with x hx; rw [qExpDensity_of_pos T a lam x hpos]
    rcases le_or_gt (a + ∑ j, lam j * T x j) 0 with hL_le | hL_pos
    · rw [max_eq_right hL_le, Real.zero_rpow (one_div_ne_zero hpos.ne')]
      have hineq := hx 0 le_rfl; dsimp [ψ] at hineq
      rw [hL0_eq x, hsgn, Real.zero_rpow h1γ.ne'] at hineq
      have hterm_nn : 0 ≤ -(1 + γ) * (a + ∑ j, lam j * T x j) * pStar x :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hL_le) (hpStar_cone.1 x)
      by_contra hne; exact not_lt_of_ge (by linarith : (pStar x) ^ (1 + γ) ≤ 0)
        (Real.rpow_pos_of_pos (lt_of_le_of_ne (hpStar_cone.1 x) (Ne.symm hne)) (1 + γ))
    · rw [max_eq_left hL_pos.le]
      have hineq := hx ((a + ∑ j, lam j * T x j) ^ (1 / γ)) (Real.rpow_nonneg hL_pos.le _)
      dsimp [ψ] at hineq; rw [hL0_eq x] at hineq; exact hpt_pos (hpStar_cone.1 x) hL_pos hineq
private theorem integral_restrict_unitInterval_eq {f F : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x : ℝ, HasDerivAt F (f x) x) :
    ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = F 1 - F 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hf.intervalIntegrable 0 1)]

/-- Non-vacuity Slater witness on `[0, 1]`: for `μ₀ = volume.restrict [0, 1]`, `T x = (x)`, and
`τ = (1 / 2)`, `τ ∈ interior {τ' | (feasibleSection μ₀ γ T τ').Nonempty}` for every `-1 < γ`. -/
theorem slater_interior_witness_unitInterval {γ : ℝ} (hγ : -1 < γ) :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let T : ℝ → (Fin 1 → ℝ) := fun x _ ↦ x; let τ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    τ ∈ interior { τ' : Fin 1 → ℝ | (feasibleSection μ₀ γ T τ').Nonempty } := by
  intro μ₀ T τ; have h1γ : 0 < 1 + γ := by linarith
  have hfin : IsFiniteMeasure μ₀ := ⟨by
    dsimp [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]; refine ⟨1 / 6, by norm_num, fun τ' hτ' ↦ ?_⟩
  let s : ℝ := 6 * (τ' 0 - 1 / 2)
  have hs_bounds : -1 < s ∧ s < 1 := abs_lt.mp <| by
    have hdist : |τ' 0 - 1 / 2| < 1 / 6 := by
      simpa [τ, Real.dist_eq] using (dist_le_pi_dist τ' τ 0).trans_lt (Metric.mem_ball.mp hτ')
    dsimp [s]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  let p : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun x ↦ (1 - s) + 2 * s * x
  have hp_bounds : ∀ x, 0 ≤ p x ∧ p x ≤ 2 := fun x ↦ by
    dsimp [p]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; refine ⟨?_, by nlinarith [hx.1, hx.2]⟩
      rw [show (1 - s) + 2 * s * x = (1 - x) * (1 - s) + x * (1 + s) by ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (by linarith))
        (mul_nonneg hx.1 (by linarith))
    · simp [hx]
  have hp_meas : Measurable p :=
    (measurable_const.add (measurable_const.mul measurable_id)).indicator measurableSet_Icc
  have hp_int : Integrable p μ₀ := (integrable_const (2 : ℝ)).mono' hp_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hp_bounds x).1]; exact (hp_bounds x).2)
  have hp_pow_int : Integrable (fun x ↦ (p x) ^ (1 + γ)) μ₀ :=
    (integrable_const ((2 : ℝ) ^ (1 + γ))).mono'
      (((continuous_id.rpow_const fun _ ↦ Or.inr h1γ.le).measurable.comp
        hp_meas).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp_bounds x).1 (1 + γ))]
      exact Real.rpow_le_rpow (hp_bounds x).1 (hp_bounds x).2 h1γ.le)
  have hp_abs_int : ∀ j : Fin 1, Integrable (fun x ↦ |T x j| * p x) μ₀ := fun j ↦ by
    refine (integrable_const (2 : ℝ)).mono'
      ((continuous_abs.measurable.mul hp_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg (T x j)) (hp_bounds x).1)]
    dsimp [T]; rw [abs_of_nonneg hx.1]; nlinarith [hx.2, (hp_bounds x).1, (hp_bounds x).2]
  have hp_mass : ∫ x, p x ∂μ₀ = 1 := by
    have hae : p =ᵐ[μ₀] fun x ↦ (1 - s) + 2 * s * x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using Set.indicator_of_mem hx _
    rw [integral_congr_ae hae]; dsimp [μ₀]
    rw [integral_restrict_unitInterval_eq (f := fun x ↦ (1 - s) + 2 * s * x)
      (F := fun x ↦ (1 - s) * x + s * x ^ 2)
      (continuous_const.add (continuous_const.mul continuous_id)) fun x ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - s) * t) (1 - s) x := by
          simpa using (hasDerivAt_id x).const_mul (1 - s)
        have hd2 : HasDerivAt (fun t : ℝ ↦ s * t ^ 2) (2 * s * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul s using 1; ring
        exact hd1.add hd2]; ring
  have hp_mom : (fun j : Fin 1 ↦ ∫ x, T x j * p x ∂μ₀) = τ' := by
    ext j; fin_cases j
    have hae : (fun x ↦ T x 0 * p x) =ᵐ[μ₀] fun x ↦ (1 - s) * x + 2 * s * x ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      dsimp [T, p]; rw [Set.indicator_of_mem hx]; ring
    rw [integral_congr_ae hae]; dsimp [μ₀]
    rw [integral_restrict_unitInterval_eq (f := fun x ↦ (1 - s) * x + 2 * s * x ^ 2)
      (F := fun x ↦ (1 - s) / 2 * x ^ 2 + 2 * s / 3 * x ^ 3)
      ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2)))
      fun x ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - s) / 2 * t ^ 2) ((1 - s) * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul ((1 - s) / 2) using 1; ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * s / 3 * t ^ 3) (2 * s * x ^ 2) x := by
          convert (hasDerivAt_pow 3 x).const_mul (2 * s / 3) using 1; ring
        exact hd1.add hd2]; dsimp [s]; ring
  exact ⟨p, mem_feasibleSection_iff.mpr
    ⟨mem_positiveCone_iff.mpr ⟨fun x ↦ (hp_bounds x).1, hp_int, hp_mass ▸ one_pos, hp_pow_int⟩,
      hp_mass, hp_abs_int, hp_mom⟩⟩
end MeasureOptimality

/-- Pointwise Shannon limit (`γ → 0`): if `(a γ - 1) / γ → α₀` and `lam γ j / γ → lam₀ j` along
`𝓝[≠] 0`, then `qExpDensity γ T (a γ) (lam γ) x → exp(α₀) * exp(∑ j, lam₀ j * T x j)`. -/
theorem tendsto_qExpDensity_shannon_limit {m : ℕ} (T : X → (Fin m → ℝ)) (a : ℝ → ℝ)
    (lam : ℝ → Fin m → ℝ) (α₀ : ℝ) (lam₀ : Fin m → ℝ) (x : X)
    (ha : Tendsto (fun γ ↦ (a γ - 1) / γ) (𝓝[≠] 0) (𝓝 α₀))
    (hlam : ∀ j, Tendsto (fun γ ↦ lam γ j / γ) (𝓝[≠] 0) (𝓝 (lam₀ j))) :
    Tendsto (fun γ ↦ qExpDensity γ T (a γ) (lam γ) x)
      (𝓝[≠] 0) (𝓝 (Real.exp α₀ * Real.exp (∑ j, lam₀ j * T x j))) := by
  let g : ℝ → ℝ := fun γ ↦ (a γ - 1) / γ + ∑ j, (lam γ j / γ) * T x j
  let L₀ : ℝ := α₀ + ∑ j, lam₀ j * T x j
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 L₀) :=
    ha.add (tendsto_finsetSum Finset.univ fun j _ ↦ (hlam j).mul_const (T x j))
  have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds fun ⦃_⦄ hU ↦ hU
  have hγg : Tendsto (fun γ ↦ γ * g γ) (𝓝[≠] 0) (𝓝 0) := by simpa only [zero_mul] using hid.mul hg
  have hbr_eq : ∀ γ : ℝ, γ ≠ 0 → a γ + ∑ j, lam γ j * T x j = 1 + γ * g γ := fun γ hγ ↦ by
    dsimp [g]; rw [mul_add, mul_div_cancel₀ _ hγ, Finset.mul_sum,
      show (∑ j, γ * (lam γ j / γ * T x j)) = ∑ j, lam γ j * T x j from
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hγ]]; ring
  let φ : ℝ → ℝ :=
    Function.update (fun u : ℝ ↦ (Real.log (1 + u) - Real.log (1 + 0)) / (u - 0)) 0 1
  have hφ_cont : ContinuousAt φ 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num) :
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0).continuousAt_div
  have hcomp : Tendsto (fun γ ↦ φ (γ * g γ)) (𝓝[≠] 0) (𝓝 1) :=
    (Function.update_self 0 1 _ : φ 0 = 1) ▸ hφ_cont.tendsto.comp hγg
  refine (show Tendsto (fun γ ↦ Real.exp (φ (γ * g γ) * g γ)) (𝓝[≠] 0)
      (𝓝 (Real.exp α₀ * Real.exp (∑ j, lam₀ j * T x j))) by
    rw [← Real.exp_add]
    exact (Real.continuous_exp.tendsto L₀).comp (by simpa only [one_mul] using hcomp.mul hg)).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin,
    hγg.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with γ hγ_ne hγg_gt
  have hγ0 : γ ≠ 0 := Set.mem_compl_singleton_iff.mp hγ_ne
  have hbr_pos : 0 < a γ + ∑ j, lam γ j * T x j := by rw [hbr_eq γ hγ0]; linarith
  have hq_eq : qExpDensity γ T (a γ) (lam γ) x = (1 + γ * g γ) ^ (1 / γ) := by
    rw [qExpDensity_def]; split_ifs <;>
      [rw [max_eq_left hbr_pos.le, hbr_eq γ hγ0]; rw [hbr_eq γ hγ0]]
  rw [hq_eq, Real.rpow_def_of_pos (by linarith : 0 < 1 + γ * g γ)]; congr 1
  by_cases hg0 : g γ = 0
  · simp [hg0]
  · dsimp [φ]; rw [Function.update_of_ne (mul_ne_zero hγ0 hg0)]
    simp only [add_zero, Real.log_one, sub_zero]; field_simp [hγ0, hg0]
end QExponential

section TwoIntegralScores
variable {X : Type*} [MeasurableSpace X]

/-- Regular two-integral composite scoring functional `ψ(∫ f U(g) dμ₀, ∫ V(g) dμ₀)`. -/
@[expose] noncomputable def twoIntegralScore (μ₀ : Measure X) (ψ : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    (f g : X → ℝ) : ℝ := ψ (∫ x, f x * U (g x) ∂μ₀) (∫ x, V (g x) ∂μ₀)
theorem twoIntegralScore_def (μ₀ : Measure X) (ψ : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (f g : X → ℝ) :
    twoIntegralScore μ₀ ψ U V f g = ψ (∫ x, f x * U (g x) ∂μ₀) (∫ x, V (g x) ∂μ₀) := rfl
@[simp, grind =]
theorem twoIntegralScore_apply (μ₀ : Measure X) (ψ : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (f g : X → ℝ) :
    twoIntegralScore μ₀ ψ U V f g = ψ (∫ x, f x * U (g x) ∂μ₀) (∫ x, V (g x) ∂μ₀) := rfl

/-- Scale-equivariance generator classification on `(0, ∞)`: any `C¹` non-constant `U` satisfying
`U(c * z) = α(c) * U(z) + β(c)` for `c, z > 0` has the form `A * log z + B` or `A * z ^ γ + B`. -/
theorem scale_equivariant_generator_dichotomy {U : ℝ → ℝ} (hU_diff : ContDiffOn ℝ 1 U (Set.Ioi 0))
    (hU_nonconst : ∃ z₁ ∈ Set.Ioi (0 : ℝ), ∃ z₂ ∈ Set.Ioi (0 : ℝ), U z₁ ≠ U z₂)
    (hU_equiv : ∀ c : ℝ, 0 < c → ∃ α β : ℝ, ∀ z : ℝ, 0 < z → U (c * z) = α * U z + β) :
    (∃ A B : ℝ, A ≠ 0 ∧ ∀ z : ℝ, 0 < z → U z = A * Real.log z + B) ∨
      (∃ γ A B : ℝ, γ ≠ 0 ∧ A ≠ 0 ∧ ∀ z : ℝ, 0 < z → U z = A * z ^ γ + B) := by
  have hDiffOn : DifferentiableOn ℝ U (Set.Ioi 0) := hU_diff.differentiableOn one_ne_zero
  have hDiffAt : ∀ z : ℝ, 0 < z → DifferentiableAt ℝ U z :=
    fun z hz ↦ hDiffOn.differentiableAt (Ioi_mem_nhds hz)
  have hContDeriv : ContinuousOn (deriv U) (Set.Ioi 0) :=
    hU_diff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hderiv_rel : ∀ c : ℝ, 0 < c → ∃ α : ℝ,
      (∃ β : ℝ, ∀ z : ℝ, 0 < z → U (c * z) = α * U z + β) ∧
      ∀ z : ℝ, 0 < z → c * deriv U (c * z) = α * deriv U z := fun c hc ↦ by
    obtain ⟨α, β, hEq⟩ := hU_equiv c hc; refine ⟨α, ⟨β, hEq⟩, fun z hz ↦ ?_⟩
    have hd_lhs : HasDerivAt (fun w : ℝ ↦ U (c * w)) (deriv U (c * z) * c) z :=
      (hDiffAt (c * z) (mul_pos hc hz)).hasDerivAt.comp z
        (by simpa using (hasDerivAt_id z).const_mul c)
    have hd_rhs : HasDerivAt (fun w : ℝ ↦ α * U w + β) (α * deriv U z) z :=
      ((hDiffAt z hz).hasDerivAt.const_mul α).add_const β
    have hev : (fun w : ℝ ↦ U (c * w)) =ᶠ[𝓝 z] fun w : ℝ ↦ α * U w + β := by
      filter_upwards [Ioi_mem_nhds hz] with w hw using hEq w hw
    linarith [(hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs]
  have hd1_ne : deriv U 1 ≠ 0 := fun hd1 ↦ by
    have hd0 : Set.EqOn (deriv U) 0 (Set.Ioi 0) := fun c hc ↦ by
      obtain ⟨α, -, hrel⟩ := hderiv_rel c hc
      have h1 := hrel 1 one_pos; rw [mul_one, hd1, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc.ne'
    rcases hU_nonconst with ⟨z₁, hz₁, z₂, hz₂, hne⟩
    exact hne (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hDiffOn hd0 hz₁ hz₂)
  let h : ℝ → ℝ := fun z ↦ z * deriv U z / deriv U 1
  have hh1 : h 1 = 1 := by dsimp [h]; rw [one_mul, div_self hd1_ne]
  have hh_mul : ∀ c z : ℝ, 0 < c → 0 < z → h (c * z) = h c * h z := fun c z hc hz ↦ by
    obtain ⟨α, -, hrel⟩ := hderiv_rel c hc
    have hc1 := hrel 1 one_pos; rw [mul_one] at hc1
    have hα : α = h c := ((div_eq_iff hd1_ne).mpr hc1).symm; have hcz := hrel z hz
    change c * z * deriv U (c * z) / deriv U 1 = h c * (z * deriv U z / deriv U 1)
    rw [← hα]; field_simp [hd1_ne]; linarith
  have hh_ne : ∀ c : ℝ, 0 < c → h c ≠ 0 := fun c hc h0 ↦ by
    obtain ⟨α, ⟨β, hEq⟩, hrel⟩ := hderiv_rel c hc
    have hc1 := hrel 1 one_pos; rw [mul_one] at hc1
    have hα0 : α = 0 := by have : h c = α := (div_eq_iff hd1_ne).mpr hc1; linarith
    rcases hU_nonconst with ⟨z₁, hz₁, z₂, hz₂, hne⟩
    have hU_const : ∀ w : ℝ, 0 < w → U w = β := fun w hw ↦ by
      have hw' := hEq (w / c) (div_pos hw hc)
      rwa [mul_div_cancel₀ w hc.ne', hα0, zero_mul, zero_add] at hw'
    exact hne ((hU_const z₁ hz₁).trans (hU_const z₂ hz₂).symm)
  have hh_pos : ∀ z : ℝ, 0 < z → 0 < h z := fun z hz ↦ by
    have hsq : h z = h (Real.sqrt z) * h (Real.sqrt z) := by
      conv_lhs => rw [← Real.mul_self_sqrt hz.le]
      exact hh_mul (Real.sqrt z) (Real.sqrt z) (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hz)
    rw [hsq]; exact mul_self_pos.mpr (hh_ne (Real.sqrt z) (Real.sqrt_pos.mpr hz))
  let gHom : ℝ →+ ℝ :=
    { toFun := fun t ↦ Real.log (h (Real.exp t)), map_zero' := by simp [hh1]
      map_add' := fun s t ↦ by
        rw [Real.exp_add, hh_mul _ _ (Real.exp_pos s) (Real.exp_pos t),
          Real.log_mul (hh_pos _ (Real.exp_pos s)).ne' (hh_pos _ (Real.exp_pos t)).ne'] }
  have hg_cont : Continuous gHom := Continuous.log
    (((continuousOn_id.mul hContDeriv).div_const (deriv U 1)).comp_continuous
      Real.continuous_exp fun t ↦ Real.exp_pos t) fun t ↦ (hh_pos _ (Real.exp_pos t)).ne'
  let γ : ℝ := gHom 1
  have hh_pow : ∀ z : ℝ, 0 < z → h z = z ^ γ := fun z hz ↦ by
    have hlog : gHom (Real.log z) = γ * Real.log z := by
      simpa [γ, mul_comm] using map_real_smul gHom hg_cont (Real.log z) (1 : ℝ)
    change Real.log (h (Real.exp (Real.log z))) = γ * Real.log z at hlog
    rw [Real.exp_log hz] at hlog; rw [← Real.exp_log (hh_pos z hz), hlog, Real.rpow_def_of_pos hz,
      mul_comm]
  have hderiv_pow : ∀ z : ℝ, 0 < z → deriv U z = deriv U 1 * (z ^ γ / z) := fun z hz ↦ by
    have h2 : z * deriv U z = z ^ γ * deriv U 1 := (div_eq_iff hd1_ne).mp (hh_pow z hz)
    field_simp [hz.ne']; linarith
  by_cases hγ : γ = 0
  · left; let W : ℝ → ℝ := fun z ↦ deriv U 1 * Real.log z
    have hW_hd : ∀ z : ℝ, 0 < z → HasDerivAt W (deriv U 1 * z⁻¹) z :=
      fun z hz ↦ (Real.hasDerivAt_log hz.ne').const_mul (deriv U 1)
    obtain ⟨B, hB⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hDiffOn
      (fun z hz ↦ (hW_hd z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [hderiv_pow z hz, hγ, Real.rpow_zero, one_div, (hW_hd z hz).deriv]
    exact ⟨deriv U 1, B, hd1_ne, fun z hz ↦ hB hz⟩
  · right; let A : ℝ := deriv U 1 / γ; let W : ℝ → ℝ := fun z ↦ A * z ^ γ
    have hW_hd : ∀ z : ℝ, 0 < z → HasDerivAt W (A * (γ * z ^ (γ - 1))) z :=
      fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul A
    obtain ⟨B, hB⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hDiffOn
      (fun z hz ↦ (hW_hd z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
        rw [hderiv_pow z hz, (hW_hd z hz).deriv, Real.rpow_sub hz, Real.rpow_one]
        dsimp [A]; field_simp [hγ]
    exact ⟨γ, A, B, hγ, div_ne_zero hd1_ne hγ, fun z hz ↦ hB hz⟩

/-- Diagonal reduction of a power-branch two-integral composite score to `sectionEntropy`. -/
theorem twoIntegralScore_diag_power_branch {μ₀ : Measure X} {γ c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {p : X → ℝ}
    (hγ : -1 < γ) (hU : ∀ z : ℝ, 0 < z → U z = z ^ γ + c)
    (hV : ∀ z : ℝ, 0 ≤ z → V z = z ^ (1 + γ)) (hp : p ∈ feasibleSection μ₀ γ T τ) :
    twoIntegralScore μ₀ ψ U V p p = sectionEntropy μ₀ γ (fun u ↦ ψ (u + c) u) p := by
  have hp_mem := mem_feasibleSection_iff.mp hp; have hp_cone := mem_positiveCone_iff.mp hp_mem.1
  have h1γ : 0 < 1 + γ := by linarith
  have hU_fun : (fun x ↦ p x * U (p x)) = fun x ↦ (p x) ^ (1 + γ) + c * p x := by
    ext x; rcases eq_or_lt_of_le (hp_cone.1 x) with hp0 | hp_pos
    · rw [← hp0, zero_mul, Real.zero_rpow h1γ.ne', mul_zero, add_zero]
    · rw [hU (p x) hp_pos, mul_add, Real.rpow_add hp_pos, Real.rpow_one]; ring
  rw [twoIntegralScore_def, sectionEntropy_def, hU_fun,
    show (fun x ↦ V (p x)) = fun x ↦ (p x) ^ (1 + γ) from funext fun x ↦ hV (p x) (hp_cone.1 x),
    integral_add hp_cone.2.2.2 (hp_cone.2.1.const_mul c), integral_const_mul, hp_mem.2.1, mul_one]

/-- Power-branch maximum-entropy equivalence for regular two-integral composite scores. -/
theorem argmaxSet_twoIntegralScore_power_branch {μ₀ : Measure X} {γ c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hγ_gt : -1 < γ) (hγ_ne : γ ≠ 0) (hU : ∀ z : ℝ, 0 < z → U z = z ^ γ + c)
    (hV : ∀ z : ℝ, 0 ≤ z → V z = z ^ (1 + γ))
    (hψ : IsAdmissibleTransform γ (fun u ↦ ψ (u + c) u)) :
    argmaxSet (feasibleSection μ₀ γ T τ) (fun p ↦ twoIntegralScore μ₀ ψ U V p p) =
      argmaxSet (feasibleSection μ₀ γ T τ) (tsallisSectionEntropy μ₀ γ) := by
  refine (?_ : _ = argmaxSet (feasibleSection μ₀ γ T τ)
      (sectionEntropy μ₀ γ (fun u ↦ ψ (u + c) u))).trans
    (argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne hψ)
  ext p; simp only [mem_argmaxSet_iff]
  exact and_congr_right fun hp ↦ forall₂_congr fun q hq ↦ by
    rw [twoIntegralScore_diag_power_branch hγ_gt hU hV hq,
      twoIntegralScore_diag_power_branch hγ_gt hU hV hp]

/-- Ordinary exponential-family density `p(x) = exp(a + ∑ j, λ_j T_j(x))`. -/
@[expose] noncomputable def expFamilyDensity {Y : Type*} {m : ℕ} (T : Y → (Fin m → ℝ)) (a : ℝ)
    (lam : Fin m → ℝ) (x : Y) : ℝ := Real.exp (a + ∑ j, lam j * T x j)
theorem expFamilyDensity_def {Y : Type*} {m : ℕ} (T : Y → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ)
    (x : Y) : expFamilyDensity T a lam x = Real.exp (a + ∑ j, lam j * T x j) := rfl
@[simp, grind =]
theorem expFamilyDensity_apply {Y : Type*} {m : ℕ} (T : Y → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ)
    (x : Y) : expFamilyDensity T a lam x = Real.exp (a + ∑ j, lam j * T x j) := rfl

/-- Strict positivity of `expFamilyDensity` everywhere. -/
theorem expFamilyDensity_pos {Y : Type*} {m : ℕ} (T : Y → (Fin m → ℝ)) (a : ℝ) (lam : Fin m → ℝ)
    (x : Y) : 0 < expFamilyDensity T a lam x := Real.exp_pos _

/-- Moment-constrained Shannon feasible section of nonnegative unit-mass densities `p` with
integrable `p log p`, integrable `|T_j| p`, and moment vector `τ`. -/
@[expose] def shannonFeasibleSection (μ₀ : Measure X) {m : ℕ} (T : X → (Fin m → ℝ))
    (τ : Fin m → ℝ) : Set (X → ℝ) :=
  { p : X → ℝ | (∀ x, 0 ≤ p x) ∧ Integrable p μ₀ ∧ (∫ x, p x ∂μ₀ = 1) ∧
      Integrable (fun x ↦ p x * Real.log (p x)) μ₀ ∧
      (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧ (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ }
theorem shannonFeasibleSection_def (μ₀ : Measure X) {m : ℕ} (T : X → (Fin m → ℝ)) (τ : Fin m → ℝ) :
    shannonFeasibleSection μ₀ T τ =
      { p : X → ℝ | (∀ x, 0 ≤ p x) ∧ Integrable p μ₀ ∧ (∫ x, p x ∂μ₀ = 1) ∧
          Integrable (fun x ↦ p x * Real.log (p x)) μ₀ ∧
          (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧
          (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ } := rfl
@[grind =]
theorem mem_shannonFeasibleSection_iff {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {τ : Fin m → ℝ} {p : X → ℝ} : p ∈ shannonFeasibleSection μ₀ T τ ↔
      (∀ x, 0 ≤ p x) ∧ Integrable p μ₀ ∧ (∫ x, p x ∂μ₀ = 1) ∧
        Integrable (fun x ↦ p x * Real.log (p x)) μ₀ ∧
        (∀ j, Integrable (fun x ↦ |T x j| * p x) μ₀) ∧
        (fun j ↦ ∫ x, T x j * p x ∂μ₀) = τ := Iff.rfl
private theorem twoIntegralScore_diag_log_branch {μ₀ : Measure X} {c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (ψ : ℝ → ℝ → ℝ) {U V : ℝ → ℝ} {p : X → ℝ}
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hp : p ∈ shannonFeasibleSection μ₀ T τ) :
    twoIntegralScore μ₀ ψ U V p p = ψ ((-∫ x, p x * Real.log (p x) ∂μ₀) + c) 1 := by
  rcases hp with ⟨hnn, hint, hmass, hlog_int, -, -⟩
  have hU_fun : (fun x ↦ p x * U (p x)) = fun x ↦ -(p x * Real.log (p x)) + c * p x := by
    ext x; rcases eq_or_lt_of_le (hnn x) with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_mul, neg_zero, mul_zero, add_zero]
    · rw [hU (p x) hp_pos]; ring
  rw [twoIntegralScore_def, hU_fun, show (fun x ↦ V (p x)) = p from funext fun x ↦ hV (p x) (hnn x),
    show ∫ x, (-(p x * Real.log (p x)) + c * p x) ∂μ₀ =
        (-∫ x, p x * Real.log (p x) ∂μ₀) + c by
      trans (∫ x, -(p x * Real.log (p x)) ∂μ₀) + ∫ x, c * p x ∂μ₀
      · exact integral_add hlog_int.neg (hint.const_mul c)
      · rw [integral_neg, integral_const_mul, hmass, mul_one], hmass]
private theorem kl_pointwise_pair {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 < y₀) :
    y - y₀ ≤ y * Real.log y - y * Real.log y₀ ∧
      (y - y₀ = y * Real.log y - y * Real.log y₀ ↔ y = y₀) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun h ↦ by subst h; ring⟩⟩
  · have hrhs : y * (y₀ / y - 1) = y₀ - y := by field_simp [hy_pos.ne']
    refine ⟨?_, ⟨fun hEq ↦ ?_, fun h ↦ by subst h; ring⟩⟩
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hy₀ hy_pos)
      rw [Real.log_div hy₀.ne' hy_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hy_pos.le; rw [hrhs, mul_sub] at hmul; linarith
    · by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hy₀ hy_pos)
        (fun h1 ↦ hne ((div_eq_one_iff_eq hy_pos.ne').mp h1).symm)
      rw [Real.log_div hy₀.ne' hy_pos.ne'] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hy_pos; rw [hrhs, mul_sub] at hmul; linarith
private theorem shannon_log_expFamily_integral {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {τ : Fin m → ℝ} {q : X → ℝ} (hT : Measurable T) (hq : q ∈ shannonFeasibleSection μ₀ T τ)
    (a : ℝ) (lam : Fin m → ℝ) :
    Integrable (fun x ↦ q x * Real.log (expFamilyDensity T a lam x)) μ₀ ∧
      ∫ x, q x * Real.log (expFamilyDensity T a lam x) ∂μ₀ = a + ∑ j, lam j * τ j := by
  rcases hq with ⟨hq_nn, hq_int, hq_mass, -, hq_abs, hq_mom⟩
  obtain ⟨hint, hval⟩ := integrable_and_integral_affine_mul hT hq_nn hq_int hq_abs a lam
  rw [show (fun x ↦ q x * Real.log (expFamilyDensity T a lam x)) =
      fun x ↦ (a + ∑ j, lam j * T x j) * q x by
    ext x; rw [expFamilyDensity_apply, Real.log_exp, mul_comm], hval, hq_mass, mul_one]
  exact ⟨hint, congrArg (a + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun hq_mom j])⟩
private theorem shannon_kl_integrals {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {τ : Fin m → ℝ} {p : X → ℝ} (hT : Measurable T) (hp : p ∈ shannonFeasibleSection μ₀ T τ)
    {a : ℝ} {lam : Fin m → ℝ} (hp₀ : expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ) :
    let p₀ := expFamilyDensity T a lam
    Integrable (p - p₀) μ₀ ∧
      Integrable ((fun x ↦ p x * Real.log (p x)) - fun x ↦ p x * Real.log (p₀ x)) μ₀ ∧
      ∫ x, (p - p₀) x ∂μ₀ = 0 ∧
      ∫ x, ((fun x ↦ p x * Real.log (p x)) - fun x ↦ p x * Real.log (p₀ x)) x ∂μ₀ =
        (∫ x, p x * Real.log (p x) ∂μ₀) - ∫ x, p₀ x * Real.log (p₀ x) ∂μ₀ := by
  intro p₀; obtain ⟨hp_aff_int, hp_aff_val⟩ := shannon_log_expFamily_integral hT hp a lam
  obtain ⟨-, hp₀_aff_val⟩ := shannon_log_expFamily_integral hT hp₀ a lam
  rcases hp with ⟨-, hp_int, hp_mass, hp_log_int, -, -⟩
  rcases hp₀ with ⟨-, hp₀_int, hp₀_mass, -, -, -⟩
  refine ⟨hp_int.sub hp₀_int, hp_log_int.sub hp_aff_int, ?_, ?_⟩
  · trans (∫ x, p x ∂μ₀) - ∫ x, p₀ x ∂μ₀
    · exact integral_sub hp_int hp₀_int
    · rw [hp_mass, hp₀_mass, sub_self]
  · trans (∫ x, p x * Real.log (p x) ∂μ₀) - ∫ x, p x * Real.log (p₀ x) ∂μ₀
    · exact integral_sub hp_log_int hp_aff_int
    · rw [hp_aff_val, ← hp₀_aff_val]

/-- Logarithmic-branch global optimality for regular two-integral composite scores. -/
theorem expFamilyDensity_mem_argmaxSet_twoIntegralScore_log_branch {μ₀ : Measure X} {c : ℝ}
    {m : ℕ} {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {a : ℝ} {lam : Fin m → ℝ} (hT : Measurable T)
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hψ : StrictMono (fun s ↦ ψ (s + c) 1))
    (hp₀ : expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ) :
    expFamilyDensity T a lam ∈
      argmaxSet (shannonFeasibleSection μ₀ T τ) (fun p ↦ twoIntegralScore μ₀ ψ U V p p) := by
  rw [mem_argmaxSet_iff]; refine ⟨hp₀, fun p hp ↦ ?_⟩
  obtain ⟨hsub1, hsub2, hlhs, hrhs⟩ := shannon_kl_integrals hT hp hp₀
  have hint_le := integral_mono hsub1 hsub2
    fun x ↦ (kl_pointwise_pair (hp.1 x) (expFamilyDensity_pos T a lam x)).1
  rw [hlhs, hrhs] at hint_le
  rw [twoIntegralScore_diag_log_branch ψ hU hV hp, twoIntegralScore_diag_log_branch ψ hU hV hp₀]
  exact hψ.monotone (by linarith)

/-- Complete maximizer characterization in the logarithmic branch of two-integral composite
scores. -/
theorem mem_argmaxSet_twoIntegralScore_log_branch_iff_ae_eq {μ₀ : Measure X} {c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {a : ℝ}
    {lam : Fin m → ℝ} {p : X → ℝ} (hT : Measurable T)
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hψ : StrictMono (fun s ↦ ψ (s + c) 1))
    (hp₀ : expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ) :
    p ∈ argmaxSet (shannonFeasibleSection μ₀ T τ) (fun q ↦ twoIntegralScore μ₀ ψ U V q q) ↔
      p ∈ shannonFeasibleSection μ₀ T τ ∧ p =ᵐ[μ₀] expFamilyDensity T a lam := by
  set p₀ := expFamilyDensity T a lam
  have hp₀_max := expFamilyDensity_mem_argmaxSet_twoIntegralScore_log_branch hT hU hV hψ hp₀
  refine ⟨fun hp_max ↦ ?_, fun ⟨hp_feas, hp_ae⟩ ↦ ?_⟩
  · have hp_feas := (mem_argmaxSet_iff.mp hp_max).1; refine ⟨hp_feas, ?_⟩
    have hscore_eq := le_antisymm
      ((mem_argmaxSet_iff.mp hp₀_max).2 p hp_feas) ((mem_argmaxSet_iff.mp hp_max).2 p₀ hp₀)
    rw [twoIntegralScore_diag_log_branch ψ hU hV hp_feas,
      twoIntegralScore_diag_log_branch ψ hU hV hp₀] at hscore_eq
    have hent_eq : ∫ x, p x * Real.log (p x) ∂μ₀ = ∫ x, p₀ x * Real.log (p₀ x) ∂μ₀ :=
      neg_injective (hψ.injective hscore_eq)
    obtain ⟨hsub1, hsub2, hlhs, hrhs⟩ := shannon_kl_integrals hT hp_feas hp₀
    have hae_eq := (integral_eq_iff_of_ae_le hsub1 hsub2
      (Eventually.of_forall fun x ↦ (kl_pointwise_pair (hp_feas.1 x)
        (expFamilyDensity_pos T a lam x)).1)).mp (by rw [hlhs, hrhs, hent_eq, sub_self])
    filter_upwards [hae_eq] with x hx
    exact (kl_pointwise_pair (hp_feas.1 x) (expFamilyDensity_pos T a lam x)).2.mp hx
  · rw [mem_argmaxSet_iff]; refine ⟨hp_feas, fun q hq ↦ ?_⟩
    have hent_eq : ∫ x, p x * Real.log (p x) ∂μ₀ = ∫ x, p₀ x * Real.log (p₀ x) ∂μ₀ :=
      integral_congr_ae (hp_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [twoIntegralScore_diag_log_branch ψ hU hV hp_feas, hent_eq,
      ← twoIntegralScore_diag_log_branch ψ hU hV hp₀]
    exact (mem_argmaxSet_iff.mp hp₀_max).2 q hq
end TwoIntegralScores

section RadialScale
variable {X : Type*} [MeasurableSpace X]

/-- Radial rescaling identity for Hölder composite scores (`g ≥ 0`, `0 < s`). -/
theorem holderCompositeScore_smul_right {μ₀ : Measure X} {γ s : ℝ} {φ : ℝ → ℝ} {f g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hs : 0 < s) : holderCompositeScore μ₀ γ φ f (s • g) =
      s ^ (1 + γ) * (∫ x, (g x) ^ (1 + γ) ∂μ₀) *
        φ ((∫ x, f x * (g x) ^ γ ∂μ₀) / (s * ∫ x, (g x) ^ (1 + γ) ∂μ₀)) := by
  have hs_split : s ^ (1 + γ) = s ^ γ * s := by
    rw [add_comm (1 : ℝ) γ, Real.rpow_add hs, Real.rpow_one]
  rw [holderCompositeScore_def, show (fun x ↦ f x * ((s • g) x) ^ γ) =
      fun x ↦ s ^ γ * (f x * (g x) ^ γ) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hs.le (hg x)]; ring,
    show (fun x ↦ ((s • g) x) ^ (1 + γ)) = fun x ↦ s ^ (1 + γ) * (g x) ^ (1 + γ) from
      funext fun x ↦ Real.mul_rpow hs.le (hg x),
    integral_const_mul, integral_const_mul, hs_split, mul_assoc (s ^ γ) s _,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs γ).ne']; ring
private theorem indicator_one_mem_positiveCone {μ₀ : Measure X} {γ : ℝ} {E : Set X}
    (hγ : -1 < γ) (hE_meas : MeasurableSet E) (hE_pos : 0 < μ₀ E) (hE_fin : μ₀ E < ⊤) :
    E.indicator (fun _ ↦ (1 : ℝ)) ∈ positiveCone μ₀ γ ∧
      (∫ x, (E.indicator (fun _ ↦ (1 : ℝ)) x) ^ (1 + γ) ∂μ₀ = μ₀.real E) ∧
      (∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x *
        (E.indicator (fun _ ↦ (1 : ℝ)) x) ^ γ ∂μ₀ = μ₀.real E) := by
  let e : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ)); have h1γ : 0 < 1 + γ := by linarith
  have he_int : Integrable e μ₀ := (integrableOn_const hE_fin.ne).integrable_indicator hE_meas
  have he_val : ∫ x, e x ∂μ₀ = μ₀.real E := by
    dsimp [e]; rw [integral_indicator_const 1 hE_meas, smul_eq_mul, mul_one]
  have he_pow : (fun x ↦ (e x) ^ (1 + γ)) = e := by
    ext x; by_cases hx : x ∈ E <;> simp [e, hx, Real.zero_rpow h1γ.ne']
  have he_cross : (fun x ↦ e x * (e x) ^ γ) = e := by ext x; by_cases hx : x ∈ E <;> simp [e, hx]
  exact ⟨mem_positiveCone_iff.mpr ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, he_int,
      he_val ▸ ENNReal.toReal_pos hE_pos.ne' hE_fin.ne, he_pow ▸ he_int⟩,
    he_pow ▸ he_val, he_cross ▸ he_val⟩
private theorem holderCompositeScore_radial_invariant_pos_of_set {μ₀ : Measure X} {γ : ℝ}
    {φ : ℝ → ℝ} {E : Set X} (hγ : 0 < γ) (hφ1 : φ 1 = -1) (hE_meas : MeasurableSet E)
    (hE_pos : 0 < μ₀ E) (hE_fin : μ₀ E < ⊤)
    (h_inv : ∀ f ∈ positiveCone μ₀ γ, ∀ g ∈ positiveCone μ₀ γ, ∀ s : ℝ, 0 < s →
      holderCompositeScore μ₀ γ φ f (s • g) = holderCompositeScore μ₀ γ φ f g) :
    ∀ z : ℝ, 0 < z → φ z = -z ^ (1 + γ) := by
  obtain ⟨he_cone, he_pow, he_cross⟩ :=
    indicator_one_mem_positiveCone (γ := γ) (by linarith) hE_meas hE_pos hE_fin
  let e : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hc_pos : 0 < μ₀.real E := ENNReal.toReal_pos hE_pos.ne' hE_fin.ne
  intro z hz; have hEq := h_inv e he_cone e he_cone (1 / z) (one_div_pos.mpr hz)
  rw [holderCompositeScore_smul_right (mem_positiveCone_iff.mp he_cone).1 (one_div_pos.mpr hz),
    holderCompositeScore_diag hγ he_cone hφ1, he_pow, he_cross,
    show μ₀.real E / ((1 / z) * μ₀.real E) = z by field_simp [hc_pos.ne', hz.ne'],
    show (1 / z) ^ (1 + γ) = (z ^ (1 + γ))⁻¹ by rw [one_div, Real.inv_rpow hz.le]] at hEq
  have hcancel : (z ^ (1 + γ))⁻¹ * φ z = -1 := mul_left_cancel₀ hc_pos.ne' (by linarith)
  rw [show φ z = z ^ (1 + γ) * ((z ^ (1 + γ))⁻¹ * φ z) by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hz (1 + γ)).ne', one_mul], hcancel]; ring

/-- On any nonzero `σ`-finite `(X, μ₀)`, radial invariance of `S_{γ,φ}` (`0 < γ`, `φ 1 = -1`)
forces `φ z = -z ^ (1 + γ)` for `z > 0`. -/
theorem holderCompositeScore_radial_invariant_pos {μ₀ : Measure X} [SigmaFinite μ₀] [NeZero μ₀]
    {γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) (hφ1 : φ 1 = -1)
    (h_inv : ∀ f ∈ positiveCone μ₀ γ, ∀ g ∈ positiveCone μ₀ γ, ∀ s : ℝ, 0 < s →
      holderCompositeScore μ₀ γ φ f (s • g) = holderCompositeScore μ₀ γ φ f g) :
    ∀ z : ℝ, 0 < z → φ z = -z ^ (1 + γ) := by
  obtain ⟨E, hE_meas, -, hE_pos, hE_fin⟩ := Measure.exists_subset_measure_lt_top MeasurableSet.univ
    (pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ₀)))
  exact holderCompositeScore_radial_invariant_pos_of_set hγ hφ1 hE_meas hE_pos hE_fin h_inv
private theorem holderCompositeScore_smul_right_of_neg_rpow {μ₀ : Measure X} {γ s : ℝ}
    {φ : ℝ → ℝ} {f g : X → ℝ} (hγ : 0 < γ) (hφ : ∀ z : ℝ, 0 ≤ z → φ z = -z ^ (1 + γ))
    (hf : f ∈ positiveCone μ₀ γ) (hg : g ∈ positiveCone μ₀ γ) (hs : 0 < s) :
    holderCompositeScore μ₀ γ φ f (s • g) = holderCompositeScore μ₀ γ φ f g := by
  have hf_mem := mem_positiveCone_iff.mp hf; have hg_mem := mem_positiveCone_iff.mp hg
  let I₁ : ℝ := ∫ x, f x * (g x) ^ γ ∂μ₀; let I₂ : ℝ := ∫ x, (g x) ^ (1 + γ) ∂μ₀
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun x ↦ mul_nonneg (hf_mem.1 x) (Real.rpow_nonneg (hg_mem.1 x) γ)
  have hI₂_pos : 0 < I₂ := integral_rpow_pos_of_mem_positiveCone (by linarith) hg
  rw [holderCompositeScore_smul_right hg_mem.1 hs, holderCompositeScore_def]
  change s ^ (1 + γ) * I₂ * φ (I₁ / (s * I₂)) = φ (I₁ / I₂) * I₂
  rw [hφ _ (div_nonneg hI₁_nn (mul_nonneg hs.le hI₂_pos.le)), hφ _ (div_nonneg hI₁_nn hI₂_pos.le),
    show I₁ / (s * I₂) = (I₁ / I₂) / s by rw [div_div, mul_comm],
    Real.div_rpow (div_nonneg hI₁_nn hI₂_pos.le) hs.le]
  field_simp [(Real.rpow_pos_of_pos hs (1 + γ)).ne']

/-- Radial invariance characterization under right-continuity at `0` (`0 < γ`, `φ 1 = -1`). -/
theorem holderCompositeScore_radial_invariant_iff {μ₀ : Measure X} [SigmaFinite μ₀] [NeZero μ₀]
    {γ : ℝ} {φ : ℝ → ℝ} (hγ : 0 < γ) (hφ1 : φ 1 = -1)
    (hφ0 : ContinuousWithinAt φ (Set.Ici 0) 0) :
    (∀ f ∈ positiveCone μ₀ γ, ∀ g ∈ positiveCone μ₀ γ, ∀ s : ℝ, 0 < s →
      holderCompositeScore μ₀ γ φ f (s • g) = holderCompositeScore μ₀ γ φ f g) ↔
    ∀ z : ℝ, 0 ≤ z → φ z = -z ^ (1 + γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  refine ⟨fun h_inv z hz ↦ ?_,
    fun hφ f hf g hg _ hs ↦ holderCompositeScore_smul_right_of_neg_rpow hγ hφ hf hg hs⟩
  have hpos := holderCompositeScore_radial_invariant_pos hγ hφ1 h_inv
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hcont : Continuous (fun w : ℝ ↦ -w ^ (1 + γ)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1γ.le).neg
    have ht₂ : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
      (by simpa [Real.zero_rpow h1γ.ne'] using
        tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0) :
        Tendsto (fun w : ℝ ↦ -w ^ (1 + γ)) (𝓝[>] 0) (𝓝 0)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with w hw using (hpos w hw).symm)
    rw [tendsto_nhds_unique (hφ0.mono Set.Ioi_subset_Ici_self) ht₂, Real.zero_rpow h1γ.ne',
      neg_zero]
  · exact hpos z hz_pos

/-- Radial invariance characterization without continuity on spaces with two disjoint positive
finite-measure sets (`0 < γ`, `φ 1 = -1`). -/
theorem holderCompositeScore_radial_invariant_iff_of_disjoint {μ₀ : Measure X} {γ : ℝ} {φ : ℝ → ℝ}
    (hγ : 0 < γ) (hφ1 : φ 1 = -1)
    (hAB : ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      0 < μ₀ A ∧ μ₀ A < ⊤ ∧ 0 < μ₀ B ∧ μ₀ B < ⊤) :
    (∀ f ∈ positiveCone μ₀ γ, ∀ g ∈ positiveCone μ₀ γ, ∀ s : ℝ, 0 < s →
      holderCompositeScore μ₀ γ φ f (s • g) = holderCompositeScore μ₀ γ φ f g) ↔
    ∀ z : ℝ, 0 ≤ z → φ z = -z ^ (1 + γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  refine ⟨fun h_inv ↦ ?_,
    fun hφ f hf g hg _ hs ↦ holderCompositeScore_smul_right_of_neg_rpow hγ hφ hf hg hs⟩
  rcases hAB with ⟨A, B, hA_meas, hB_meas, hdisj, hA_pos, hA_fin, hB_pos, hB_fin⟩
  obtain ⟨heA, -, -⟩ := indicator_one_mem_positiveCone (γ := γ) (by linarith) hA_meas hA_pos hA_fin
  obtain ⟨heB, hB_pow, -⟩ :=
    indicator_one_mem_positiveCone (γ := γ) (by linarith) hB_meas hB_pos hB_fin
  let eA : X → ℝ := A.indicator (fun _ ↦ (1 : ℝ)); let eB : X → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hcB_pos : 0 < μ₀.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  intro z hz; rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hcross0 : ∫ x, eA x * (eB x) ^ γ ∂μ₀ = 0 := by
      rw [show (fun x ↦ eA x * (eB x) ^ γ) = 0 by
        ext x; by_cases hxA : x ∈ A
        · simp [eA, eB, hxA, hdisj.notMem_of_mem_left hxA, Real.zero_rpow hγ.ne']
        · simp [eA, hxA]]; exact integral_zero X ℝ
    have hEq := h_inv eA heA eB heB 2 zero_lt_two
    rw [holderCompositeScore_smul_right (mem_positiveCone_iff.mp heB).1 zero_lt_two,
      holderCompositeScore_def, hcross0, hB_pow, zero_div, zero_div] at hEq
    have h2_gt : (1 : ℝ) < 2 ^ (1 + γ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1γ
    have hφ0 : φ 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linarith : (2 ^ (1 + γ) - 1) * (μ₀.real B * φ 0) = 0)).resolve_left
        (sub_ne_zero.mpr h2_gt.ne'))).resolve_left hcB_pos.ne'
    rw [hφ0, Real.zero_rpow h1γ.ne', neg_zero]
  · exact holderCompositeScore_radial_invariant_pos_of_set hγ hφ1 hA_meas hA_pos hA_fin h_inv z
      hz_pos

/-- Radial invariance of `pseudoSphericalScore μ₀ γ f (s • g)` for `0 < γ`, `g ≥ 0`, `0 < s`. -/
theorem pseudoSphericalScore_smul_right {μ₀ : Measure X} {γ s : ℝ} {f g : X → ℝ}
    (hγ : 0 < γ) (hg : ∀ x, 0 ≤ g x) (hs : 0 < s) :
    pseudoSphericalScore μ₀ γ f (s • g) = pseudoSphericalScore μ₀ γ f g := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [pseudoSphericalScore_def, pseudoSphericalScore_def, show (fun x ↦ f x * ((s • g) x) ^ γ) =
      fun x ↦ s ^ γ * (f x * (g x) ^ γ) by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hs.le (hg x)]; ring,
    show (fun x ↦ ((s • g) x) ^ (1 + γ)) = fun x ↦ s ^ (1 + γ) * (g x) ^ (1 + γ) from
      funext fun x ↦ Real.mul_rpow hs.le (hg x),
    integral_const_mul, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hs.le _)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hg x) (1 + γ)), ← Real.rpow_mul hs.le,
    mul_div_cancel₀ γ h1γ.ne', neg_div, neg_div,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs γ).ne']

/-- Equivalence between `holderCompositeScore` (`φ z = -z ^ (1 + γ)`) and `pseudoSphericalScore`. -/
theorem holderCompositeScore_eq_neg_rpow_pseudoSphericalScore {μ₀ : Measure X} {γ : ℝ}
    {φ : ℝ → ℝ} {f g : X → ℝ} (hγ : 0 < γ) (hφ : ∀ z : ℝ, 0 ≤ z → φ z = -z ^ (1 + γ))
    (hf : f ∈ positiveCone μ₀ γ) (hg : g ∈ positiveCone μ₀ γ) :
    holderCompositeScore μ₀ γ φ f g = -(-pseudoSphericalScore μ₀ γ f g) ^ (1 + γ) := by
  have hf_mem := mem_positiveCone_iff.mp hf; have hg_mem := mem_positiveCone_iff.mp hg
  have h1γ : 0 < 1 + γ := by linarith
  let I₁ : ℝ := ∫ x, f x * (g x) ^ γ ∂μ₀; let I₂ : ℝ := ∫ x, (g x) ^ (1 + γ) ∂μ₀
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun x ↦ mul_nonneg (hf_mem.1 x) (Real.rpow_nonneg (hg_mem.1 x) γ)
  have hI₂_pos : 0 < I₂ := integral_rpow_pos_of_mem_positiveCone (by linarith) hg
  rw [holderCompositeScore_def, pseudoSphericalScore_def]
  change φ (I₁ / I₂) * I₂ = -(-(-I₁ / I₂ ^ (γ / (1 + γ)))) ^ (1 + γ)
  rw [neg_div, neg_neg, hφ _ (div_nonneg hI₁_nn hI₂_pos.le), Real.div_rpow hI₁_nn hI₂_pos.le,
    Real.div_rpow hI₁_nn (Real.rpow_nonneg hI₂_pos.le _), ← Real.rpow_mul hI₂_pos.le,
    div_mul_cancel₀ γ h1γ.ne',
    show I₂ ^ (1 + γ) = I₂ ^ γ * I₂ by rw [Real.rpow_add hI₂_pos, Real.rpow_one, mul_comm]]
  field_simp [hI₂_pos.ne', (Real.rpow_pos_of_pos hI₂_pos γ).ne']

/-- Basu–Harris–Hjort–Jones density-power generating function `φ_{dp}(z) = -(1 + γ) * z + γ`. -/
@[expose] def densityPowerGenerator (γ z : ℝ) : ℝ := -(1 + γ) * z + γ
theorem densityPowerGenerator_def (γ z : ℝ) : densityPowerGenerator γ z = -(1 + γ) * z + γ := rfl
@[simp, grind =]
theorem densityPowerGenerator_apply (γ z : ℝ) : densityPowerGenerator γ z = -(1 + γ) * z + γ := rfl

/-- Diagonal normalization `φ_{dp}(1) = -1` of the density-power generating function. -/
theorem densityPowerGenerator_one (γ : ℝ) : densityPowerGenerator γ 1 = -1 := by
  rw [densityPowerGenerator_apply]; ring

/-- Properness bound `-z ^ (1 + γ) ≤ densityPowerGenerator γ z` for `0 < γ` and `0 ≤ z`. -/
theorem neg_rpow_le_densityPowerGenerator {γ z : ℝ} (hγ : 0 < γ) (hz : 0 ≤ z) :
    -z ^ (1 + γ) ≤ densityPowerGenerator γ z := by
  have htan := (rpow_tangent_pos_pair hγ zero_le_one hz).1
  rw [Real.one_rpow, Real.one_rpow] at htan; rw [densityPowerGenerator_apply]; linarith

/-- Contrast witness on `[0, 1]`: for `0 < γ`, the density-power score is NOT radially invariant on
`positiveCone (volume.restrict (Set.Icc 0 1)) γ`. -/
theorem not_radial_invariant_densityPowerGenerator {γ : ℝ} (hγ : 0 < γ) :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ¬ (∀ f ∈ positiveCone μ₀ γ, ∀ g ∈ positiveCone μ₀ γ, ∀ s : ℝ, 0 < s →
        holderCompositeScore μ₀ γ (densityPowerGenerator γ) f (s • g) =
          holderCompositeScore μ₀ γ (densityPowerGenerator γ) f g) := by
  intro μ₀ h_inv
  have hμA : μ₀ (Set.Icc 0 (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    dsimp [μ₀]; rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]; norm_num
  have hμB : μ₀ (Set.Ioc (1 / 2) 1) = ENNReal.ofReal (1 / 2) := by
    dsimp [μ₀]; rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))),
      Real.volume_Ioc]; norm_num
  have h0 := (holderCompositeScore_radial_invariant_iff_of_disjoint hγ (densityPowerGenerator_one γ)
    ⟨Set.Icc 0 (1 / 2), Set.Ioc (1 / 2) 1, measurableSet_Icc, measurableSet_Ioc,
      Set.disjoint_left.mpr fun _ hxA hxB ↦ by linarith [hxA.2, hxB.1],
      by rw [hμA]; norm_num, by rw [hμA]; exact ENNReal.ofReal_lt_top,
      by rw [hμB]; norm_num, by rw [hμB]; exact ENNReal.ofReal_lt_top⟩).mp h_inv 0 le_rfl
  rw [densityPowerGenerator_apply, Real.zero_rpow (by linarith)] at h0; linarith
end RadialScale
end Papers.arxiv_2607_16547
