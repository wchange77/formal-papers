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

public import Papers.arxiv_2607_16547.QExponential

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Shannon KKT Necessity for Two-Integral Composite Scores (Corollary 2)

This file completes the formalization of Corollary 2 (Section 3.3,
`projective_MaxEnt_arXiv.tex:384-406`) of Hideitsu Hino, *"Projective Maximum Entropy: Universality
and Acceptance-Region Calibration"*, `arXiv:2607.16547v1`, under standard Lean axioms.

## Main declarations

* `argmaxSet_twoIntegralScore_log_branch`: Equivalence of global maximizers between the
  logarithmic-branch two-integral composite score and Shannon entropy on
  `shannonFeasibleSection μ₀ T τ`.
* `exists_expFamilyDensity_ae_of_mem_argmaxSet_shannon`: Infinite-dimensional KKT necessity for
  Shannon entropy over `shannonFeasibleSection μ₀ T τ` under Slater's interior moment condition on
  any `σ`-finite `(X, μ₀)`.
* `exists_expFamilyDensity_ae_of_mem_argmaxSet_twoIntegralScore_log_branch`: KKT necessity in the
  logarithmic branch of Corollary 2 (`expFamilyDensity`).
* `exists_qExpDensity_ae_of_mem_argmaxSet_twoIntegralScore_power_branch`: KKT necessity in the
  power branch of Corollary 2 (`qExpDensity`).
* `shannon_slater_interior_witness_unitInterval`: Unconditional Slater non-vacuity witness for
  `shannonFeasibleSection` on `[0, 1]`.
-/

public section

namespace Papers.arxiv_2607_16547

open MeasureTheory Filter
open scoped Topology

section ShannonKKT

variable {X : Type*} [MeasurableSpace X]

private theorem integrable_stat_mul_shannon {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r : X → ℝ} (hT : Measurable T) (hr_nn : ∀ x, 0 ≤ r x) (hr_int : Integrable r μ₀)
    (hr_abs : ∀ j, Integrable (fun x ↦ |T x j| * r x) μ₀) (j : Fin m) :
    Integrable (fun x ↦ T x j * r x) μ₀ :=
  (hr_abs j).mono' (((measurable_pi_iff.mp hT j).aestronglyMeasurable).mul
    hr_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hr_nn x)])

private theorem integrable_and_integral_affine_mul_shannon {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} {q : X → ℝ} (hT : Measurable T) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_int : Integrable q μ₀) (hq_abs : ∀ j, Integrable (fun x ↦ |T x j| * q x) μ₀)
    (a : ℝ) (lam : Fin m → ℝ) :
    Integrable (fun x ↦ (a + ∑ j, lam j * T x j) * q x) μ₀ ∧
      ∫ x, (a + ∑ j, lam j * T x j) * q x ∂μ₀ =
        a * (∫ x, q x ∂μ₀) + ∑ j, lam j * ∫ x, T x j * q x ∂μ₀ := by
  have hterm : ∀ j, Integrable (fun x ↦ lam j * (T x j * q x)) μ₀ :=
    fun j ↦ (integrable_stat_mul_shannon hT hq_nn hq_int hq_abs j).const_mul (lam j)
  have hsum : Integrable (fun x ↦ ∑ j, lam j * (T x j * q x)) μ₀ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm j
  have hfun : (fun x ↦ (a + ∑ j, lam j * T x j) * q x) =
      fun x ↦ a * q x + ∑ j, lam j * (T x j * q x) := by
    ext x; rw [add_mul, Finset.sum_mul]
    exact congrArg (a * q x + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hfun]; refine ⟨(hq_int.const_mul a).add hsum, ?_⟩
  rw [integral_add (hq_int.const_mul a) hsum, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ hterm j]
  exact congrArg (a * ∫ x, q x ∂μ₀ + ·)
    (Finset.sum_congr rfl fun j _ ↦ integral_const_mul (lam j) _)

private theorem twoIntegralScore_diag_log_branch' {μ₀ : Measure X} {c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (ψ : ℝ → ℝ → ℝ) {U V : ℝ → ℝ} {p : X → ℝ}
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hp : p ∈ shannonFeasibleSection μ₀ T τ) :
    twoIntegralScore μ₀ ψ U V p p = ψ ((-∫ x, p x * Real.log (p x) ∂μ₀) + c) 1 := by
  rcases hp with ⟨hnn, hint, hmass, hlog_int, -, -⟩
  have hU_fun : (fun x ↦ p x * U (p x)) = fun x ↦ -(p x * Real.log (p x)) + c * p x := by
    ext x; rcases eq_or_lt_of_le (hnn x) with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_mul, neg_zero, mul_zero, add_zero]
    · rw [hU (p x) hp_pos]; ring
  rw [twoIntegralScore_def, hU_fun,
    show (fun x ↦ V (p x)) = p from funext fun x ↦ hV (p x) (hnn x),
    show ∫ x, (-(p x * Real.log (p x)) + c * p x) ∂μ₀ =
        (-∫ x, p x * Real.log (p x) ∂μ₀) + c by
      trans (∫ x, -(p x * Real.log (p x)) ∂μ₀) + ∫ x, c * p x ∂μ₀
      · exact integral_add hlog_int.neg (hint.const_mul c)
      · rw [integral_neg, integral_const_mul, hmass, mul_one], hmass]

private theorem kl_pointwise_pair' {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 < y₀) :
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

private def shannonCone (μ₀ : Measure X) {m : ℕ} (T : X → (Fin m → ℝ)) : Set (X → ℝ) :=
  { r : X → ℝ | (∀ x, 0 ≤ r x) ∧ Integrable r μ₀ ∧
      Integrable (fun x ↦ r x * Real.log (r x)) μ₀ ∧ ∀ j, Integrable (fun x ↦ |T x j| * r x) μ₀ }

private theorem zero_mem_shannonCone (μ₀ : Measure X) {m : ℕ} (T : X → (Fin m → ℝ)) :
    (0 : X → ℝ) ∈ shannonCone μ₀ T := by
  refine ⟨fun _ ↦ le_rfl, integrable_zero X ℝ μ₀, ?_, fun j ↦ ?_⟩
  · rw [show (fun x : X ↦ (0 : X → ℝ) x * Real.log ((0 : X → ℝ) x)) = 0 from
      funext fun _ ↦ zero_mul _]
    exact integrable_zero X ℝ μ₀
  · rw [show (fun x : X ↦ |T x j| * (0 : X → ℝ) x) = 0 from funext fun _ ↦ mul_zero _]
    exact integrable_zero X ℝ μ₀

private theorem smul_mem_shannonCone {μ₀ : Measure X} {c : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r : X → ℝ} (hc : 0 ≤ c) (hr : r ∈ shannonCone μ₀ T) : c • r ∈ shannonCone μ₀ T := by
  rcases hr with ⟨hnn, hint, hlog, habs⟩
  refine ⟨fun x ↦ mul_nonneg hc (hnn x), hint.smul c, ?_, fun j ↦ ?_⟩
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [show (fun x ↦ ((0 : ℝ) • r) x * Real.log (((0 : ℝ) • r) x)) = 0 from
        funext fun _ ↦ by simp]
      exact integrable_zero X ℝ μ₀
    · have hfun : (fun x ↦ (c • r) x * Real.log ((c • r) x)) =
          fun x ↦ c * (r x * Real.log (r x)) + (c * Real.log c) * r x := by
        ext x; rcases eq_or_lt_of_le (hnn x) with hr0 | hr_pos
        · simp [← hr0]
        · simp only [Pi.smul_apply, smul_eq_mul, Real.log_mul hc_pos.ne' hr_pos.ne']
          ring
      rw [hfun]; exact (hlog.const_mul c).add (hint.const_mul (c * Real.log c))
  · exact (show (fun x ↦ |T x j| * (c • r) x) = fun x ↦ c * (|T x j| * r x) from
      funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) ▸ (habs j).const_mul c

private theorem mul_log_add_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a + b * Real.log b ≤ (a + b) * Real.log (a + b) ∧
      (a + b) * Real.log (a + b) ≤ a * Real.log a + b * Real.log b + Real.log 2 * (a + b) := by
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    have h1 : a * Real.log a ≤ a * Real.log (a + b) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log ha_pos (by linarith)) ha
    have h2 : b * Real.log b ≤ b * Real.log (a + b) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hb_pos (by linarith)) hb
    linarith
  · have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]
    · have hmid : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) *
          Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) =
          (1 / 2 : ℝ) * ((a + b) * Real.log (a + b) - Real.log 2 * (a + b)) := by
        rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
          Real.log_div hab_pos.ne' two_ne_zero]
        ring
      rw [hmid] at hconv; linarith

private theorem add_mem_shannonCone {μ₀ : Measure X} {m : ℕ} {T : X → (Fin m → ℝ)}
    {r₁ r₂ : X → ℝ} (hr₁ : r₁ ∈ shannonCone μ₀ T) (hr₂ : r₂ ∈ shannonCone μ₀ T) :
    r₁ + r₂ ∈ shannonCone μ₀ T := by
  rcases hr₁ with ⟨hnn₁, hint₁, hlog₁, habs₁⟩; rcases hr₂ with ⟨hnn₂, hint₂, hlog₂, habs₂⟩
  have hnn : ∀ x, 0 ≤ (r₁ + r₂) x := fun x ↦ add_nonneg (hnn₁ x) (hnn₂ x)
  have hint : Integrable (r₁ + r₂) μ₀ := hint₁.add hint₂
  refine ⟨hnn, hint, ?_, fun j ↦ (show (fun x ↦ |T x j| * (r₁ + r₂) x) =
      fun x ↦ |T x j| * r₁ x + |T x j| * r₂ x from
    funext fun _ ↦ by simp only [Pi.add_apply]; ring) ▸ (habs₁ j).add (habs₂ j)⟩
  refine ((hlog₁.norm.add hlog₂.norm).add (hint.const_mul (Real.log 2))).mono'
    (Real.continuous_mul_log.comp_aestronglyMeasurable hint.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hlow, hupp⟩ := mul_log_add_bounds (hnn₁ x) (hnn₂ x)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := neg_le_abs (r₁ x * Real.log (r₁ x))
    have h2 := neg_le_abs (r₂ x * Real.log (r₂ x))
    have h3 : 0 ≤ Real.log 2 * (r₁ x + r₂ x) := mul_nonneg hlog2_nn (hnn x)
    dsimp only [Pi.add_apply, Real.norm_eq_abs] at *; linarith
  · have h1 := le_abs_self (r₁ x * Real.log (r₁ x))
    have h2 := le_abs_self (r₂ x * Real.log (r₂ x))
    dsimp only [Pi.add_apply, Real.norm_eq_abs] at *; linarith

private theorem sum_mem_shannonCone {ι : Type*} {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, f i ∈ shannonCone μ₀ T) : (fun x ↦ ∑ i ∈ s, f i x) ∈ shannonCone μ₀ T := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f (· ∈ shannonCone μ₀ T)
    (fun _ _ ↦ add_mem_shannonCone) (zero_mem_shannonCone μ₀ T) hf

private theorem shannonFeasibleSection_subset_shannonCone {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {p : X → ℝ} (hp : p ∈ shannonFeasibleSection μ₀ T τ) :
    p ∈ shannonCone μ₀ T :=
  ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

private theorem shannon_epigraph_convex {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (hT : Measurable T) (IStar : ℝ) :
    Convex ℝ { z : ℝ × ℝ × (Fin m → ℝ) | ∃ r ∈ shannonCone μ₀ T,
      (∫ x, r x * Real.log (r x) ∂μ₀) - IStar < z.1 ∧
        (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 } := by
  rintro ⟨u₁, w₁, v₁⟩ ⟨r₁, hr₁, hu₁, hw₁, hv₁⟩ ⟨u₂, w₂, v₂⟩ ⟨r₂, hr₂, hu₂, hw₂, hv₂⟩
    a b ha hb hab
  dsimp only at hu₁ hw₁ hv₁ hu₂ hw₂ hv₂
  have hr_cone := add_mem_shannonCone (smul_mem_shannonCone ha hr₁) (smul_mem_shannonCone hb hr₂)
  refine ⟨a • r₁ + b • r₂, hr_cone, ?_, ?_, ?_⟩
  · have hrhs_int : Integrable
        (fun x ↦ a * (r₁ x * Real.log (r₁ x)) + b * (r₂ x * Real.log (r₂ x))) μ₀ :=
      (hr₁.2.2.1.const_mul a).add (hr₂.2.2.1.const_mul b)
    have hlog_conv : ∫ x, (a • r₁ + b • r₂) x * Real.log ((a • r₁ + b • r₂) x) ∂μ₀ ≤
        a * (∫ x, r₁ x * Real.log (r₁ x) ∂μ₀) + b * (∫ x, r₂ x * Real.log (r₂ x) ∂μ₀) := by
      have hint := integral_mono hr_cone.2.2.1 hrhs_int fun x ↦
        Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hr₁.1 x)) (Set.mem_Ici.mpr (hr₂.1 x))
          ha hb hab
      rw [integral_add (hr₁.2.2.1.const_mul a) (hr₂.2.2.1.const_mul b),
        integral_const_mul, integral_const_mul] at hint
      exact hint
    have hI : IStar = a * IStar + b * IStar := by rw [← add_mul, hab, one_mul]
    change (∫ x, (a • r₁ + b • r₂) x * Real.log ((a • r₁ + b • r₂) x) ∂μ₀) - IStar <
      a * u₁ + b * u₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left hu₁ ha_pos, mul_le_mul_of_nonneg_left hu₂.le hb]
  · change (∫ x, (a * r₁ x + b * r₂ x) ∂μ₀) - 1 = a * w₁ + b * w₂
    rw [integral_add (hr₁.2.1.const_mul a) (hr₂.2.1.const_mul b), integral_const_mul,
      integral_const_mul, show ∫ x, r₁ x ∂μ₀ = w₁ + 1 by linarith,
      show ∫ x, r₂ x ∂μ₀ = w₂ + 1 by linarith]; linear_combination hab
  · ext j
    have h1 := integrable_stat_mul_shannon hT hr₁.1 hr₁.2.1 hr₁.2.2.2 j
    have h2 := integrable_stat_mul_shannon hT hr₂.1 hr₂.2.1 hr₂.2.2.2 j
    change (∫ x, T x j * (a • r₁ + b • r₂) x ∂μ₀) - τ j = a * v₁ j + b * v₂ j
    rw [show (fun x ↦ T x j * (a • r₁ + b • r₂) x) =
        fun x ↦ a * (T x j * r₁ x) + b * (T x j * r₂ x) by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul,
      show ∫ x, T x j * r₁ x ∂μ₀ = v₁ j + τ j by linarith [congr_fun hv₁ j],
      show ∫ x, T x j * r₂ x ∂μ₀ = v₂ j + τ j by linarith [congr_fun hv₂ j]]
    linear_combination (τ j) * hab

private theorem shannon_epigraph_interior_nonempty {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} (hT : Measurable T)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (shannonFeasibleSection μ₀ T τ').Nonempty })
    (IStar : ℝ) :
    ∃ (u₀ w_rad v_rad : ℝ), 0 < w_rad ∧ 0 < v_rad ∧
      (Set.Ioi u₀ ×ˢ (Set.Ioo (-w_rad) w_rad ×ˢ Metric.ball (0 : Fin m → ℝ) v_rad)) ⊆
        { z : ℝ × ℝ × (Fin m → ℝ) | ∃ r ∈ shannonCone μ₀ T,
          (∫ x, r x * Real.log (r x) ∂μ₀) - IStar < z.1 ∧
            (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 } := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hSlater)
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let shift : Option (Fin m × Bool) → Fin m → ℝ
    | none => 0 | some (j, true) => Pi.single j δ | some (j, false) => -Pi.single j δ
  have hmem : ∀ i, (shannonFeasibleSection μ₀ T (τ + shift i)).Nonempty := fun i ↦ by
    apply (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    rw [Metric.mem_closedBall, dist_pi_le_iff hδ.le]; intro k; cases i with
    | none => simp [shift, hδ.le]
    | some jb =>
      rcases jb with ⟨j, _ | _⟩ <;> by_cases hkj : k = j <;>
        simp [shift, hkj, abs_of_pos hδ, hδ.le]
  let pV : Option (Fin m × Bool) → (X → ℝ) := fun i ↦ (hmem i).choose
  have hpV : ∀ i, pV i ∈ shannonFeasibleSection μ₀ T (τ + shift i) := fun i ↦ (hmem i).choose_spec
  let MEnt : ℝ := ∑ i, |∫ x, pV i x * Real.log (pV i x) ∂μ₀|
  have hMEnt_nn : 0 ≤ MEnt := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let M : ℝ := (m : ℝ) + 1; have hM_pos : 0 < M := by positivity
  let u₀ : ℝ := 2 * MEnt + 2 * Real.log 2 - IStar + 1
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
  have hP_cone : P ∈ shannonCone μ₀ T := sum_mem_shannonCone Finset.univ fun i _ ↦
    smul_mem_shannonCone (hwt_nn i) (shannonFeasibleSection_subset_shannonCone (hpV i))
  have hP_mass : ∫ x, P x ∂μ₀ = 1 := by
    dsimp [P]; rw [integral_finsetSum Finset.univ fun i _ ↦ (hpV i).2.1.const_mul _]
    have hterm : ∀ i, ∫ x, wt i * pV i x ∂μ₀ = wt i := fun i ↦ by
      rw [integral_const_mul, (hpV i).2.2.1, mul_one]
    simp_rw [hterm]; exact hwt_sum
  have hP_log_le : ∫ x, P x * Real.log (P x) ∂μ₀ ≤ MEnt := by
    have hrhs_int : Integrable (fun x ↦ ∑ i, wt i * (pV i x * Real.log (pV i x))) μ₀ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hpV i).2.2.2.1.const_mul _
    have hmono := integral_mono hP_cone.2.2.1 hrhs_int fun x ↦
      Real.convexOn_mul_log.map_sum_le (fun i _ ↦ hwt_nn i) hwt_sum
        fun i _ ↦ Set.mem_Ici.mpr ((hpV i).1 x)
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hpV i).2.2.2.1.const_mul _] at hmono
    refine hmono.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hwt_nn i)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hwt_le1 i))
  let r : X → ℝ := s • P
  have hr_cone : r ∈ shannonCone μ₀ T := smul_mem_shannonCone hs_pos.le hP_cone
  refine ⟨r, hr_cone, ?_, ?_, ?_⟩
  · have hr_log : ∫ x, r x * Real.log (r x) ∂μ₀ =
        s * ∫ x, P x * Real.log (P x) ∂μ₀ + s * Real.log s := by
      have hfun : (fun x ↦ r x * Real.log (r x)) =
          fun x ↦ s * (P x * Real.log (P x)) + (s * Real.log s) * P x := by
        ext x; rcases eq_or_lt_of_le (hP_cone.1 x) with hP0 | hP_pos
        · simp [r, ← hP0]
        · rw [show r x = s * P x from rfl, Real.log_mul hs_pos.ne' hP_pos.ne']; ring
      rw [hfun, integral_add (hP_cone.2.2.1.const_mul s) (hP_cone.2.1.const_mul _),
        integral_const_mul, integral_const_mul, hP_mass, mul_one]
    have hs_mul_le : s * ∫ x, P x * Real.log (P x) ∂μ₀ ≤ 2 * MEnt :=
      (mul_le_mul_of_nonneg_left hP_log_le hs_pos.le).trans
        (mul_le_mul_of_nonneg_right hs_lt.le hMEnt_nn)
    have hs_log_le : s * Real.log s ≤ 2 * Real.log 2 := by
      rcases le_or_gt (Real.log s) 0 with hlog_le | hlog_pos
      · exact (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hlog_le).trans
          (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))
      · exact mul_le_mul hs_lt.le (Real.log_le_log hs_pos hs_lt.le) hlog_pos.le zero_le_two
    change (∫ x, r x * Real.log (r x) ∂μ₀) - IStar < u
    have hu' : u₀ < u := hu; dsimp [u₀] at hu'; linarith
  · change (∫ x, s * P x ∂μ₀) - 1 = w; rw [integral_const_mul, hP_mass, mul_one]; dsimp [s]; ring
  · ext k
    have hP_mom : ∫ x, T x k * P x ∂μ₀ = τ k + y k := by
      rw [show (fun x ↦ T x k * P x) = fun x ↦ ∑ i, wt i * (T x k * pV i x) by
          ext x; dsimp [P]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦ ?_]
      · have hterm : ∀ i, ∫ x, wt i * (T x k * pV i x) ∂μ₀ = wt i * (τ + shift i) k := fun i ↦ by
          rw [integral_const_mul, congr_fun (hpV i).2.2.2.2.2 k]
        simp_rw [hterm]; exact hwt_mom k
      · exact (integrable_stat_mul_shannon hT (hpV i).1 (hpV i).2.1 (hpV i).2.2.2.2.1 k).const_mul _
    change (∫ x, T x k * r x ∂μ₀) - τ k = v k
    rw [show (fun x ↦ T x k * r x) = fun x ↦ s * (T x k * P x) from
        funext fun _ ↦ by dsimp [r]; ring, integral_const_mul, hP_mom]; dsimp [y]
    rw [mul_add, mul_div_cancel₀ _ hs_pos.ne']; dsimp [s]; ring

private theorem shannon_kkt_lagrange_multipliers {μ₀ : Measure X} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {pStar : X → ℝ} (hT : Measurable T)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (shannonFeasibleSection μ₀ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (shannonFeasibleSection μ₀ T τ)
      (fun p ↦ -∫ x, p x * Real.log (p x) ∂μ₀)) :
    ∃ (A₀ : ℝ) (B₀ : Fin m → ℝ), ∀ r ∈ shannonCone μ₀ T,
      ∫ x, (pStar x * Real.log (pStar x) - (A₀ + ∑ j, B₀ j * T x j) * pStar x) ∂μ₀ ≤
        ∫ x, (r x * Real.log (r x) - (A₀ + ∑ j, B₀ j * T x j) * r x) ∂μ₀ := by
  have hpStar_feas := (mem_argmaxSet_iff.mp hpStar).1
  let IStar : ℝ := ∫ x, pStar x * Real.log (pStar x) ∂μ₀
  let K : Set (ℝ × ℝ × (Fin m → ℝ)) :=
    { z | ∃ r ∈ shannonCone μ₀ T, (∫ x, r x * Real.log (r x) ∂μ₀) - IStar < z.1 ∧
      (∫ x, r x ∂μ₀) - 1 = z.2.1 ∧ (fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j) = z.2.2 }
  obtain ⟨u₀, w_rad, v_rad, hw_rad, hv_rad, hU_sub⟩ :=
    shannon_epigraph_interior_nonempty hT hSlater IStar
  have hK_int : (interior K).Nonempty := Set.Nonempty.mono
    (interior_maximal hU_sub (isOpen_Ioi.prod (isOpen_Ioo.prod Metric.isOpen_ball)))
    ⟨(u₀ + 1, 0, 0), by simp [hw_rad, hv_rad]⟩
  have h0_not_K : (0 : ℝ × ℝ × (Fin m → ℝ)) ∉ K := by
    rintro ⟨r, hr, hu, hw, hv⟩
    change (∫ x, r x * Real.log (r x) ∂μ₀) - IStar < 0 at hu
    have hr_mass : ∫ x, r x ∂μ₀ = 1 := sub_eq_zero.mp hw
    have hr_feas : r ∈ shannonFeasibleSection μ₀ T τ :=
      ⟨hr.1, hr.2.1, hr_mass, hr.2.2.1, hr.2.2.2, funext fun j ↦ sub_eq_zero.mp (congr_fun hv j)⟩
    have hmax := (mem_argmaxSet_iff.mp hpStar).2 r hr_feas
    dsimp only [IStar] at hu; linarith
  obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (shannon_epigraph_convex hT IStar) (fun h ↦ h0_not_K (interior_subset h)) hK_int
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
    have h := hf_le0 (1, 0, 0) ⟨pStar, shannonFeasibleSection_subset_shannonCone hpStar_feas,
      by dsimp [IStar]; linarith, sub_eq_zero.mpr hpStar_feas.2.2.1,
      funext fun j ↦ sub_eq_zero.mpr (congr_fun hpStar_feas.2.2.2.2.2 j)⟩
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
  have hsub_eval : ∀ q ∈ shannonCone μ₀ T,
      ∫ x, (q x * Real.log (q x) - (A₀ + ∑ j, B₀ j * T x j) * q x) ∂μ₀ =
        (∫ x, q x * Real.log (q x) ∂μ₀) -
          (A₀ * (∫ x, q x ∂μ₀) + ∑ j, B₀ j * ∫ x, T x j * q x ∂μ₀) := fun q hq ↦ by
    obtain ⟨hq_int, hq_val⟩ := integrable_and_integral_affine_mul_shannon hT hq.1 hq.2.1 hq.2.2.2
      A₀ B₀
    trans (∫ x, q x * Real.log (q x) ∂μ₀) - ∫ x, (A₀ + ∑ j, B₀ j * T x j) * q x ∂μ₀
    · exact integral_sub hq.2.2.1 hq_int
    · rw [hq_val]
  refine ⟨A₀, B₀, fun r hr ↦ ?_⟩
  have hineq : A₀ * (∫ x, r x ∂μ₀ - 1) + ∑ j, B₀ j * ((∫ x, T x j * r x ∂μ₀) - τ j) ≤
      (∫ x, r x * Real.log (r x) ∂μ₀) - IStar := by
    refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
    let u := (∫ x, r x * Real.log (r x) ∂μ₀) - IStar + δ'
    have hf_z := hf_le0 (u, (∫ x, r x ∂μ₀) - 1, fun j ↦ (∫ x, T x j * r x ∂μ₀) - τ j)
      ⟨r, hr, by dsimp [u]; linarith, rfl, rfl⟩
    rw [hf_decomp] at hf_z
    have hdiv := (div_le_iff₀ hc_pos).mpr
      (show α * (∫ x, r x ∂μ₀ - 1) + ∑ j, β j * (∫ x, T x j * r x ∂μ₀ - τ j) ≤ u * (-η) by
        linarith)
    rwa [show (α * (∫ x, r x ∂μ₀ - 1) + ∑ j, β j * (∫ x, T x j * r x ∂μ₀ - τ j)) / (-η) =
        A₀ * (∫ x, r x ∂μ₀ - 1) + ∑ j, B₀ j * (∫ x, T x j * r x ∂μ₀ - τ j) by
      rw [add_div, div_mul_eq_mul_div, Finset.sum_div]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (div_mul_eq_mul_div _ _ _).symm)] at hdiv
  rw [hsub_eval pStar (shannonFeasibleSection_subset_shannonCone hpStar_feas), hsub_eval r hr,
    hpStar_feas.2.2.1, mul_one,
    show (∑ j, B₀ j * ∫ x, T x j * pStar x ∂μ₀) = ∑ j, B₀ j * τ j from
      Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun hpStar_feas.2.2.2.2.2 j]]
  have hdiff_sum : (∑ j, B₀ j * ((∫ x, T x j * r x ∂μ₀) - τ j)) =
      (∑ j, B₀ j * ∫ x, T x j * r x ∂μ₀) - ∑ j, B₀ j * τ j := by
    simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
  dsimp [IStar] at hineq; linarith

/-- Logarithmic-branch maximum-entropy equivalence for regular two-integral composite scores:
maximizing `twoIntegralScore μ₀ ψ U V p p` over `shannonFeasibleSection μ₀ T τ` is equivalent to
maximizing the Shannon entropy `-∫ x, p x * Real.log (p x) ∂μ₀`. -/
theorem argmaxSet_twoIntegralScore_log_branch {μ₀ : Measure X} {c : ℝ} {m : ℕ}
    {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hψ : StrictMono (fun s ↦ ψ (s + c) 1)) :
    argmaxSet (shannonFeasibleSection μ₀ T τ) (fun p ↦ twoIntegralScore μ₀ ψ U V p p) =
      argmaxSet (shannonFeasibleSection μ₀ T τ) (fun p ↦ -∫ x, p x * Real.log (p x) ∂μ₀) := by
  ext p; simp only [mem_argmaxSet_iff]
  refine and_congr_right fun hp ↦ forall₂_congr fun q hq ↦ ?_
  rw [twoIntegralScore_diag_log_branch' ψ hU hV hq, twoIntegralScore_diag_log_branch' ψ hU hV hp]
  exact hψ.le_iff_le

/-- Infinite-dimensional Karush–Kuhn–Tucker necessity for Shannon entropy under Slater's interior
moment condition: on any `σ`-finite `(X, μ₀)`, any maximizer `pStar` of `-∫ p log p dμ₀` over
`shannonFeasibleSection μ₀ T τ` equals a feasible exponential-family density
`expFamilyDensity T a lam` `μ₀`-a.e. -/
theorem exists_expFamilyDensity_ae_of_mem_argmaxSet_shannon {μ₀ : Measure X} [SigmaFinite μ₀]
    {m : ℕ} {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ} {pStar : X → ℝ} (hT : Measurable T)
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (shannonFeasibleSection μ₀ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (shannonFeasibleSection μ₀ T τ)
      (fun p ↦ -∫ x, p x * Real.log (p x) ∂μ₀)) :
    ∃ (a : ℝ) (lam : Fin m → ℝ), pStar =ᵐ[μ₀] expFamilyDensity T a lam ∧
      expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ := by
  have hpStar_feas := (mem_argmaxSet_iff.mp hpStar).1
  have hpStar_cone := shannonFeasibleSection_subset_shannonCone hpStar_feas
  obtain ⟨A₀, B₀, hmin⟩ := shannon_kkt_lagrange_multipliers hT hSlater hpStar
  let L₀ : X → ℝ := fun x ↦ A₀ + ∑ j, B₀ j * T x j
  let ψ : X → ℝ → ℝ := fun x c ↦ c * Real.log c - L₀ x * c
  have hψ_int : ∀ r ∈ shannonCone μ₀ T, Integrable (fun x ↦ ψ x (r x)) μ₀ := fun r hr ↦
    hr.2.2.1.sub (integrable_and_integral_affine_mul_shannon hT hr.1 hr.2.1 hr.2.2.2 A₀ B₀).1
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
      (S.indicator (fun _ ↦ c) + Sᶜ.indicator pStar) ∈ shannonCone μ₀ T := by
    intro k S hS_meas hS_sub c hc
    let r := S.indicator (fun _ ↦ c) + Sᶜ.indicator pStar
    have hμS : μ₀ S < ⊤ := (measure_mono hS_sub).trans_lt (hE_fin k)
    refine ⟨fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hc, hpStar_cone.1 x],
      ((integrableOn_const hμS.ne).integrable_indicator hS_meas).add
        (hpStar_cone.2.1.indicator hS_meas.compl),
      (show (fun x ↦ r x * Real.log (r x)) = S.indicator (fun _ ↦ c * Real.log c) +
          Sᶜ.indicator (fun x ↦ pStar x * Real.log (pStar x)) by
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
      Real.continuous_mul_log.sub (continuous_const.mul continuous_id)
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
  let a : ℝ := A₀ - 1; let lam : Fin m → ℝ := B₀
  have hae_eq : pStar =ᵐ[μ₀] expFamilyDensity T a lam := by
    filter_upwards [hae_all] with x hx
    let y₀ : ℝ := expFamilyDensity T a lam x
    have hy₀_pos : 0 < y₀ := expFamilyDensity_pos T a lam x
    have hlog_y₀ : Real.log y₀ = L₀ x - 1 := by
      rw [show y₀ = Real.exp (a + ∑ j, lam j * T x j) from expFamilyDensity_apply T a lam x,
        Real.log_exp]
      dsimp [a, lam, L₀]; ring
    have hineq := hx y₀ hy₀_pos.le
    dsimp [ψ] at hineq
    have hkl := kl_pointwise_pair' (hpStar_cone.1 x) hy₀_pos
    rw [hlog_y₀] at hineq hkl
    have heq : pStar x - y₀ = pStar x * Real.log (pStar x) - pStar x * (L₀ x - 1) :=
      le_antisymm hkl.1 (by linarith)
    exact hkl.2.mp heq
  refine ⟨a, lam, hae_eq, ?_⟩
  have hp₀_feas : expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ :=
    ⟨fun x ↦ (expFamilyDensity_pos T a lam x).le,
      hpStar_feas.2.1.congr hae_eq,
      (integral_congr_ae hae_eq).symm.trans hpStar_feas.2.2.1,
      hpStar_feas.2.2.2.1.congr (hae_eq.mono fun _ hx ↦ by dsimp only; rw [hx]),
      fun j ↦ (hpStar_feas.2.2.2.2.1 j).congr (hae_eq.mono fun _ hx ↦ by dsimp only; rw [hx]),
      funext fun j ↦ (integral_congr_ae (hae_eq.mono fun _ hx ↦ by rw [hx])).symm.trans
        (congr_fun hpStar_feas.2.2.2.2.2 j)⟩
  exact hp₀_feas

/-- Logarithmic-branch KKT necessity for regular two-integral composite scores under Slater's
interior moment condition (Corollary 2, logarithmic branch). -/
theorem exists_expFamilyDensity_ae_of_mem_argmaxSet_twoIntegralScore_log_branch {μ₀ : Measure X}
    [SigmaFinite μ₀] {c : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ}
    {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {pStar : X → ℝ} (hT : Measurable T)
    (hU : ∀ z : ℝ, 0 < z → U z = -Real.log z + c) (hV : ∀ z : ℝ, 0 ≤ z → V z = z)
    (hψ : StrictMono (fun s ↦ ψ (s + c) 1))
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (shannonFeasibleSection μ₀ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (shannonFeasibleSection μ₀ T τ)
      (fun p ↦ twoIntegralScore μ₀ ψ U V p p)) :
    ∃ (a : ℝ) (lam : Fin m → ℝ), pStar =ᵐ[μ₀] expFamilyDensity T a lam ∧
      expFamilyDensity T a lam ∈ shannonFeasibleSection μ₀ T τ := by
  rw [argmaxSet_twoIntegralScore_log_branch hU hV hψ] at hpStar
  exact exists_expFamilyDensity_ae_of_mem_argmaxSet_shannon hT hSlater hpStar

/-- Power-branch KKT necessity for regular two-integral composite scores under Slater's interior
moment condition (Corollary 2, power branch). -/
theorem exists_qExpDensity_ae_of_mem_argmaxSet_twoIntegralScore_power_branch {μ₀ : Measure X}
    [SigmaFinite μ₀] {γ c : ℝ} {m : ℕ} {T : X → (Fin m → ℝ)} {τ : Fin m → ℝ}
    {ψ : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {pStar : X → ℝ} (hT : Measurable T) (hγ_gt : -1 < γ)
    (hγ_ne : γ ≠ 0) (hU : ∀ z : ℝ, 0 < z → U z = z ^ γ + c)
    (hV : ∀ z : ℝ, 0 ≤ z → V z = z ^ (1 + γ))
    (hψ : IsAdmissibleTransform γ (fun u ↦ ψ (u + c) u))
    (hSlater : τ ∈ interior { τ' : Fin m → ℝ | (feasibleSection μ₀ γ T τ').Nonempty })
    (hpStar : pStar ∈ argmaxSet (feasibleSection μ₀ γ T τ)
      (fun p ↦ twoIntegralScore μ₀ ψ U V p p)) :
    ∃ (a : ℝ) (lam : Fin m → ℝ), pStar =ᵐ[μ₀] qExpDensity γ T a lam ∧
      (γ < 0 → ∀ᵐ x ∂μ₀, 0 < a + ∑ j, lam j * T x j) := by
  rw [argmaxSet_twoIntegralScore_power_branch hγ_gt hγ_ne hU hV hψ,
    ← argmaxSet_sectionEntropy_eq_tsallis hγ_gt hγ_ne (isAdmissibleTransform_tsallisTransform γ)]
      at hpStar
  exact exists_qExpDensity_ae_of_mem_argmaxSet hT hγ_gt hγ_ne
    (isAdmissibleTransform_tsallisTransform γ) hSlater hpStar

private theorem integral_restrict_unitInterval_eq' {f F : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x : ℝ, HasDerivAt F (f x) x) :
    ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = F 1 - F 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hf.intervalIntegrable 0 1)]

/-- Non-vacuity Slater witness for `shannonFeasibleSection` on `[0, 1]`: for
`μ₀ = volume.restrict [0, 1]`, `T x = (x)`, and `τ = (1 / 2)`,
`τ ∈ interior {τ' | (shannonFeasibleSection μ₀ T τ').Nonempty}`. -/
theorem shannon_slater_interior_witness_unitInterval :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let T : ℝ → (Fin 1 → ℝ) := fun x _ ↦ x
    let τ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    τ ∈ interior { τ' : Fin 1 → ℝ | (shannonFeasibleSection μ₀ T τ').Nonempty } := by
  intro μ₀ T τ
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
  have hp_log_int : Integrable (fun x ↦ p x * Real.log (p x)) μ₀ := by
    refine (integrable_const (max (1 : ℝ) (2 * Real.log 2))).mono'
      ((Real.continuous_mul_log.measurable.comp hp_meas).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hx0 := (hp_bounds x).1; have hx2 := (hp_bounds x).2
    rw [Real.norm_eq_abs, abs_le]; constructor
    · linarith [Real.self_sub_one_le_mul_log hx0, le_max_left (1 : ℝ) (2 * Real.log 2)]
    · have hlog : p x * Real.log (p x) ≤ 2 * Real.log 2 := by
        rcases eq_or_lt_of_le hx0 with hp0 | hp_pos
        · rw [← hp0, zero_mul]; exact mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
        · rcases le_or_gt (Real.log (p x)) 0 with hle | hpos
          · exact (mul_nonpos_of_nonneg_of_nonpos hx0 hle).trans
              (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))
          · exact mul_le_mul hx2 (Real.log_le_log hp_pos hx2) hpos.le zero_le_two
      exact hlog.trans (le_max_right _ _)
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
    rw [integral_restrict_unitInterval_eq' (f := fun x ↦ (1 - s) + 2 * s * x)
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
    rw [integral_restrict_unitInterval_eq' (f := fun x ↦ (1 - s) * x + 2 * s * x ^ 2)
      (F := fun x ↦ (1 - s) / 2 * x ^ 2 + 2 * s / 3 * x ^ 3)
      ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2)))
      fun x ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - s) / 2 * t ^ 2) ((1 - s) * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul ((1 - s) / 2) using 1; ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * s / 3 * t ^ 3) (2 * s * x ^ 2) x := by
          convert (hasDerivAt_pow 3 x).const_mul (2 * s / 3) using 1; ring
        exact hd1.add hd2]; dsimp [s]; ring
  exact ⟨p, mem_shannonFeasibleSection_iff.mpr
    ⟨fun x ↦ (hp_bounds x).1, hp_int, hp_mass, hp_log_int, hp_abs_int, hp_mom⟩⟩

end ShannonKKT

end Papers.arxiv_2607_16547
