module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.Defs
import all Papers.arxiv_2103_16537.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Square-Root-Velocity-Transform and Pre-Shape Space Geometry

Regularity of the scaled Square-Root-Velocity-Transform (SRVT), inverse SRVT reconstruction,
spherical metric structure on `PreShapeSpace d`, and explicit pre-shape geodesics together with
a sharpness witness for unequal pointwise SRVT norms.

## Main declarations

* `Papers.arxiv_2103_16537.continuousOn_derivWithin_of_isC1Immersion`, `curveLength_pos`,
  `continuousOn_srvt`, `srvt_ne_zero`, `srvt_l2_norm_sq`, `srvInner_self`, `abs_srvInner_le_one`:
  basic regularity and unit-$L^2$-sphere normalisation of the scaled SRVT.
* `Papers.arxiv_2103_16537.invSrvt_srvt`, `preShapeEquiv_invSrvt_srvt`, `srvt_invSrvt`,
  `srvt_translate_scale`, `srvDist_translate_scale`, `srvDist_eq_zero_iff_preShapeEquiv`,
  `srvDist_triangle`, `preShapeDist`, `instMetricSpacePreShapeSpace`: inverse SRVT, translation
  and positive scale invariance, and the spherical metric on `PreShapeSpace d`.
* `Papers.arxiv_2103_16537.NonnegNoncollinearOn01`, `isC1Immersion_preShapeGeodesicCurve`,
  `srvDist_left_preShapeGeodesicCurve`, `srvDist_right_preShapeGeodesicCurve`,
  `exists_preShapeGeodesicCurve_not_immersion`: pre-shape geodesics and sharpness witness.

## Source correspondence

* `chapters/preliminaries.tex` (`arXiv:2103.16537`): `\label{eq:SRVT}` (lines 9–31),
  `\label{eq:dist2}` (lines 32–55), `\label{eq:geodesic}` (lines 57–78).

## Formalization notes

In `chapters/preliminaries.tex` line 64 (`arXiv:2103.16537`), the condition
$q_1(t) \neq -q_2(t)$ for all $t \in I$ ensures nowhere-vanishing geodesic velocity only when
$\lvert q_1(t)\rvert = \lvert q_2(t)\rvert$; because $q_1, q_2$ are normalised in $L^2(I)$ rather
than pointwise, if $q_2(t_0) = -\alpha q_1(t_0)$ with $\alpha > 0$, $\alpha \neq 1$, then
$w(1 - \tau) q_1(t_0) + w(\tau) q_2(t_0) = 0$ at an interior $\tau \in (0, 1)$
(`exists_preShapeGeodesicCurve_not_immersion`). Replacing $q_1(t) \neq -q_2(t)$ by absence of
negative collinearity (`NonnegNoncollinearOn01`) guarantees that all geodesic interpolants remain
immersions (`isC1Immersion_preShapeGeodesicCurve`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology

/-! ### Part 1: Unit Interval Helpers and SRVT Regularity -/

/-- Unique differentiability of the closed unit interval $[0, 1]$. -/
theorem uniqueDiffOn_unitInterval01 : UniqueDiffOn ℝ unitInterval01 := by
  rw [unitInterval01_def]
  exact uniqueDiffOn_Icc zero_lt_one

/-- Clamp projection $\mathbb{R} \to [0, 1]$ extending continuous maps from $[0, 1]$ to
$\mathbb{R}$. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

/-- Definitional unfolding of `clamp01`. -/
theorem clamp01_def (t : ℝ) : clamp01 t = max 0 (min t 1) := by rfl

/-- Continuity of `clamp01`. -/
theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `clamp01` takes values in $[0, 1]$. -/
theorem clamp01_mem_unitInterval01 (t : ℝ) : clamp01 t ∈ unitInterval01 := by
  rw [mem_unitInterval01_iff, clamp01_def]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

@[simp]
theorem clamp01_eq_self {t : ℝ} (ht : t ∈ unitInterval01) : clamp01 t = t := by
  rw [mem_unitInterval01_iff] at ht
  rw [clamp01_def, min_eq_left ht.2, max_eq_right ht.1]

private lemma zero_mem_unitInterval01 : (0 : ℝ) ∈ unitInterval01 := by simp

private lemma one_mem_unitInterval01 : (1 : ℝ) ∈ unitInterval01 := by simp

private lemma uIcc_zero_one : uIcc (0 : ℝ) 1 = unitInterval01 := by
  rw [unitInterval01_def, uIcc_of_le zero_le_one]

@[simp]
theorem preShapeSetoid_rel_iff {d : ℕ} {c₁ c₂ : ImmersionCurve d} :
    @HasEquiv.Equiv (ImmersionCurve d) (@instHasEquivOfSetoid _ (preShapeSetoid d)) c₁ c₂ ↔
      PreShapeEquiv c₁.1 c₂.1 := by
  rfl

/-- If a continuous non-negative function on $[0, 1]$ has zero integral on $[0, 1]$, it vanishes
identically on $[0, 1]$. -/
private lemma eq_zero_on_unitInterval01_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f unitInterval01) (hf_nonneg : ∀ t ∈ unitInterval01, 0 ≤ f t)
    (hf_int : (∫ t in (0 : ℝ)..1, f t) = 0) :
    ∀ t ∈ unitInterval01, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nonneg t₀ ht₀) (Ne.symm hne)
  have hnhds : {t : ℝ | f t₀ / 2 < f t} ∈ 𝓝[unitInterval01] t₀ :=
    hf_cont.continuousWithinAt ht₀ (Ioi_mem_nhds (half_lt_self hpos))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  rcases hnhds with ⟨δ, hδ, hsub⟩
  rw [mem_unitInterval01_iff] at ht₀
  let a := max 0 (t₀ - δ / 2)
  let b := min 1 (t₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hlow : ∀ t ∈ Icc a b, f t₀ / 2 ≤ f t := by
    intro t ht
    have htu : t ∈ unitInterval01 :=
      mem_unitInterval01_iff.mpr ⟨ha0.trans ht.1, ht.2.trans hb1⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₀ - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      have h2 : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact le_of_lt (hsub ⟨hdist, htu⟩)
  have hf_ii : IntervalIntegrable f volume 0 1 := by
    rw [unitInterval01_def] at hf_cont
    exact hf_cont.intervalIntegrable_of_Icc zero_le_one
  have h1 : IntervalIntegrable f volume 0 a := hf_ii.mono_set
    (by rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (hab.le.trans hb1))
  have h2 : IntervalIntegrable f volume a b := hf_ii.mono_set
    (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hb1)
  have h3 : IntervalIntegrable f volume b 1 := hf_ii.mono_set
    (by rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (ha0.trans hab.le))
  have split1 := intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3)
  have split2 := intervalIntegral.integral_add_adjacent_intervals h2 h3
  have nonneg1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦
      hf_nonneg t (mem_unitInterval01_iff.mpr ⟨ht.1, ht.2.trans (hab.le.trans hb1)⟩)
  have nonneg3 : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb1 fun t ht ↦
      hf_nonneg t (mem_unitInterval01_iff.mpr ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩)
  have pos2 : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    calc (b - a) * (f t₀ / 2)
      _ = ∫ _ in a..b, (f t₀ / 2) := by simp [smul_eq_mul]; ring
      _ ≤ ∫ t in a..b, f t :=
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const h2 hlow
  have hpos_ab : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

/-- Quadratic expansion of $\int_0^1 \lVert a q_1(t) + b q_2(t)\rVert^2\,dt$ for continuous curves
on $[0, 1]$. -/
private lemma integral_norm_smul_add_smul_sq {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖a • q₁ t + b • q₂ t‖ ^ 2) =
      a ^ 2 * (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) +
      2 * a * b * (∫ t in (0 : ℝ)..1, ⟪q₁ t, q₂ t⟫_ℝ) +
      b ^ 2 * (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) := by
  rw [unitInterval01_def] at hq₁ hq₂
  have hi₁ : IntervalIntegrable (fun t ↦ ‖q₁ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₁).intervalIntegrable_of_Icc zero_le_one
  have hi₂ : IntervalIntegrable (fun t ↦ ‖q₂ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₂).intervalIntegrable_of_Icc zero_le_one
  have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪q₁ t, q₂ t⟫_ℝ) volume 0 1 :=
    (hq₁.inner hq₂).intervalIntegrable_of_Icc zero_le_one
  have hpt : (∫ t in (0 : ℝ)..1, ‖a • q₁ t + b • q₂ t‖ ^ 2) =
      ∫ t in (0 : ℝ)..1,
        ((a ^ 2 * ‖q₁ t‖ ^ 2 + (2 * a * b) * ⟪q₁ t, q₂ t⟫_ℝ) + b ^ 2 * ‖q₂ t‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hpt,
    intervalIntegral.integral_add ((hi₁.const_mul _).add (hi₁₂.const_mul _)) (hi₂.const_mul _),
    intervalIntegral.integral_add (hi₁.const_mul _) (hi₁₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Congruence of `curveLength` for curves agreeing on $[0, 1]$. -/
theorem curveLength_congr {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : EqOn c₁ c₂ unitInterval01) : curveLength c₁ = curveLength c₂ := by
  rw [curveLength_def, curveLength_def]
  apply intervalIntegral.integral_congr
  rw [uIcc_zero_one]
  intro t ht
  dsimp only
  rw [derivWithin_congr h (h ht)]

/-- Congruence of `srvt` on $[0, 1]$ for curves agreeing on $[0, 1]$. -/
theorem srvt_congr {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : EqOn c₁ c₂ unitInterval01) {t : ℝ} (ht : t ∈ unitInterval01) :
    srvt c₁ t = srvt c₂ t := by
  rw [srvt_def, srvt_def, curveLength_congr h, derivWithin_congr h (h ht)]

/-- Congruence of `srvInner` for curves agreeing on $[0, 1]$. -/
theorem srvInner_congr {d : ℕ} {c₁ c₁' c₂ c₂' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : EqOn c₁ c₁' unitInterval01) (h₂ : EqOn c₂ c₂' unitInterval01) :
    srvInner c₁ c₂ = srvInner c₁' c₂' := by
  rw [srvInner_def, srvInner_def]
  apply intervalIntegral.integral_congr
  rw [uIcc_zero_one]
  intro t ht
  dsimp only
  rw [srvt_congr h₁ ht, srvt_congr h₂ ht]

/-- Congruence of `srvDist` for curves agreeing on $[0, 1]$. -/
theorem srvDist_congr {d : ℕ} {c₁ c₁' c₂ c₂' : ℝ → EuclideanSpace ℝ (Fin d)}
    (h₁ : EqOn c₁ c₁' unitInterval01) (h₂ : EqOn c₂ c₂' unitInterval01) :
    srvDist c₁ c₂ = srvDist c₁' c₂' := by
  rw [srvDist_def, srvDist_def, srvInner_congr h₁ h₂]

/-- The velocity `derivWithin c unitInterval01` of a $C^1$ immersion is continuous on $[0, 1]$. -/
theorem continuousOn_derivWithin_of_isC1Immersion {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) :
    ContinuousOn (derivWithin c unitInterval01) unitInterval01 :=
  (isC1Immersion_iff.mp hc).1.continuousOn_derivWithin uniqueDiffOn_unitInterval01 le_rfl

/-- Every $C^1$ immersion has strictly positive arc length. -/
theorem curveLength_pos {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c) :
    0 < curveLength c := by
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun t ↦ ‖derivWithin c unitInterval01 t‖) unitInterval01 :=
    continuous_norm.comp_continuousOn (continuousOn_derivWithin_of_isC1Immersion hc)
  have hnonneg : 0 ≤ curveLength c := by
    rw [curveLength_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have heq0 : curveLength c = 0 := le_antisymm hle hnonneg
  rw [curveLength_def] at heq0
  have hz := eq_zero_on_unitInterval01_of_integral_eq_zero hcont (fun _ _ ↦ norm_nonneg _) heq0
    0 zero_mem_unitInterval01
  exact (isC1Immersion_iff.mp hc).2 0 zero_mem_unitInterval01 (norm_eq_zero.mp hz)

/-- The scaled SRVT of a $C^1$ immersion is continuous on $[0, 1]$. -/
theorem continuousOn_srvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c) :
    ContinuousOn (srvt c) unitInterval01 := by
  have hd := continuousOn_derivWithin_of_isC1Immersion hc
  have hnorm : ContinuousOn (fun t ↦ Real.sqrt ‖derivWithin c unitInterval01 t‖) unitInterval01 :=
    Real.continuous_sqrt.comp_continuousOn (continuous_norm.comp_continuousOn hd)
  have hinv : ContinuousOn (fun t ↦ (Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹)
      unitInterval01 :=
    hnorm.inv₀ fun t ht ↦
      Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr ((isC1Immersion_iff.mp hc).2 t ht))
  have hsmul : ContinuousOn (fun t ↦ (Real.sqrt (curveLength c))⁻¹ •
      ((Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ • derivWithin c unitInterval01 t))
      unitInterval01 :=
    (hinv.smul hd).const_smul (Real.sqrt (curveLength c))⁻¹
  exact hsmul.congr fun t _ ↦ srvt_def c t

/-- Pointwise squared norm of the scaled SRVT on $[0, 1]$. -/
theorem srvt_norm_sq {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    ‖srvt c t‖ ^ 2 = ‖derivWithin c unitInterval01 t‖ / curveLength c := by
  have hL : 0 < curveLength c := curveLength_pos hc
  have hv : 0 < ‖derivWithin c unitInterval01 t‖ :=
    norm_pos_iff.mpr ((isC1Immersion_iff.mp hc).2 t ht)
  rw [srvt_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hL), abs_of_pos (Real.sqrt_pos.mpr hv)]
  calc ((Real.sqrt (curveLength c))⁻¹ *
        ((Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ * ‖derivWithin c unitInterval01 t‖)) ^ 2
    _ = ((Real.sqrt (curveLength c)) ^ 2)⁻¹ *
          (((Real.sqrt ‖derivWithin c unitInterval01 t‖) ^ 2)⁻¹ *
            ‖derivWithin c unitInterval01 t‖ ^ 2) := by ring
    _ = (curveLength c)⁻¹ *
          (‖derivWithin c unitInterval01 t‖⁻¹ * ‖derivWithin c unitInterval01 t‖ ^ 2) := by
          rw [Real.sq_sqrt hL.le, Real.sq_sqrt hv.le]
    _ = ‖derivWithin c unitInterval01 t‖ / curveLength c := by field_simp [hv.ne', hL.ne']

/-- The scaled SRVT of a $C^1$ immersion is nowhere zero on $[0, 1]$. -/
theorem srvt_ne_zero {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {t : ℝ} (ht : t ∈ unitInterval01) : srvt c t ≠ 0 := by
  intro h0
  have hsq := srvt_norm_sq hc ht
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [div_pos (norm_pos_iff.mpr ((isC1Immersion_iff.mp hc).2 t ht)) (curveLength_pos hc)]

/-- The scaled SRVT maps every $C^1$ immersion into the unit sphere of $L^2(I; \mathbb{R}^d)$. -/
theorem srvt_l2_norm_sq {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c) :
    (∫ t in (0 : ℝ)..1, ‖srvt c t‖ ^ 2) = 1 := by
  have hL : 0 < curveLength c := curveLength_pos hc
  have hcongr : ∫ t in (0 : ℝ)..1, ‖srvt c t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖derivWithin c unitInterval01 t‖ / curveLength c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    exact fun t ht ↦ srvt_norm_sq hc ht
  rw [hcongr, intervalIntegral.integral_div, ← curveLength_def, div_self hL.ne']

/-- Self inner product of the SRVT of a $C^1$ immersion is $1$. -/
theorem srvInner_self {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c) :
    srvInner c c = 1 := by
  rw [srvInner_def]
  have hcongr : (∫ t in (0 : ℝ)..1, ⟪srvt c t, srvt c t⟫_ℝ) =
      ∫ t in (0 : ℝ)..1, ‖srvt c t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ real_inner_self_eq_norm_sq (srvt c t)
  rw [hcongr, srvt_l2_norm_sq hc]

/-- Symmetry of the SRVT $L^2$ inner product. -/
theorem srvInner_comm {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvInner c₁ c₂ = srvInner c₂ c₁ := by
  rw [srvInner_def, srvInner_def]
  exact intervalIntegral.integral_congr fun t _ ↦ real_inner_comm (srvt c₂ t) (srvt c₁ t)

/-- Symmetry of the SRV distance. -/
theorem srvDist_comm {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvDist c₁ c₂ = srvDist c₂ c₁ := by
  rw [srvDist_def, srvDist_def, srvInner_comm]

/-- Cauchy–Schwarz bound $\lvert \langle Q(c_1), Q(c_2)\rangle_{L^2}\rvert \le 1$ for $C^1$
immersions. -/
theorem abs_srvInner_le_one {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    |srvInner c₁ c₂| ≤ 1 := by
  have hsub : 0 ≤ ∫ t in (0 : ℝ)..1, ‖(1 : ℝ) • srvt c₁ t + (-1 : ℝ) • srvt c₂ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hadd : 0 ≤ ∫ t in (0 : ℝ)..1, ‖(1 : ℝ) • srvt c₁ t + (1 : ℝ) • srvt c₂ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [integral_norm_smul_add_smul_sq (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) 1 (-1),
    srvt_l2_norm_sq hc₁, srvt_l2_norm_sq hc₂, ← srvInner_def] at hsub
  rw [integral_norm_smul_add_smul_sq (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) 1 1,
    srvt_l2_norm_sq hc₁, srvt_l2_norm_sq hc₂, ← srvInner_def] at hadd
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Non-negativity of the SRV distance. -/
theorem srvDist_nonneg {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ srvDist c₁ c₂ := by
  rw [srvDist_def]
  exact Real.arccos_nonneg _

/-- Upper bound $\mathrm{dist}(c_1, c_2) \le \pi$ on the SRV distance. -/
theorem srvDist_le_pi {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvDist c₁ c₂ ≤ Real.pi := by
  rw [srvDist_def]
  exact Real.arccos_le_pi _

/-- Cosine of the SRV distance between two $C^1$ immersions recovers their SRVT inner product. -/
theorem cos_srvDist {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    Real.cos (srvDist c₁ c₂) = srvInner c₁ c₂ := by
  have habs := abs_le.mp (abs_srvInner_le_one hc₁ hc₂)
  rw [srvDist_def]
  exact Real.cos_arccos habs.1 habs.2

/-- Self SRV distance of a $C^1$ immersion vanishes. -/
theorem srvDist_self {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c) :
    srvDist c c = 0 := by
  rw [srvDist_def, srvInner_self hc, Real.arccos_one]

/-! ### Part 2: Inverse SRVT, Pre-Shape Metric, and Pre-Shape Geodesics -/

private lemma norm_srvt_smul_srvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) {t : ℝ} (ht : t ∈ unitInterval01) :
    ‖srvt c t‖ • srvt c t = (curveLength c)⁻¹ • derivWithin c unitInterval01 t := by
  have hL : 0 < curveLength c := curveLength_pos hc
  have hv : 0 < ‖derivWithin c unitInterval01 t‖ :=
    norm_pos_iff.mpr ((isC1Immersion_iff.mp hc).2 t ht)
  rw [srvt_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
    abs_of_pos (Real.sqrt_pos.mpr hL), abs_of_pos (Real.sqrt_pos.mpr hv), smul_smul, smul_smul]
  congr 1
  calc (Real.sqrt (curveLength c))⁻¹ *
        ((Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ * ‖derivWithin c unitInterval01 t‖) *
        (Real.sqrt (curveLength c))⁻¹ * (Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹
    _ = ((Real.sqrt (curveLength c)) ^ 2)⁻¹ *
          (((Real.sqrt ‖derivWithin c unitInterval01 t‖) ^ 2)⁻¹ *
            ‖derivWithin c unitInterval01 t‖) := by ring
    _ = (curveLength c)⁻¹ * (‖derivWithin c unitInterval01 t‖⁻¹ *
          ‖derivWithin c unitInterval01 t‖) := by rw [Real.sq_sqrt hL.le, Real.sq_sqrt hv.le]
    _ = (curveLength c)⁻¹ := by rw [inv_mul_cancel₀ hv.ne', mul_one]

/-- Fundamental theorem of calculus on subintervals $[0, t] \subseteq [0, 1]$ for $C^1$ curves. -/
theorem integral_derivWithin_unitInterval01_eq_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ → E} (hc : ContDiffOn ℝ 1 c unitInterval01)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    (∫ s in (0 : ℝ)..t, derivWithin c unitInterval01 s) = c t - c 0 := by
  have ht' := mem_unitInterval01_iff.mp ht
  rcases eq_or_lt_of_le ht'.1 with rfl | hpos
  · simp
  · have hc_cont : ContinuousOn c (Icc 0 t) :=
      hc.continuousOn.mono (by rw [unitInterval01_def]; exact Icc_subset_Icc_right ht'.2)
    have hd_cont : ContinuousOn (derivWithin c unitInterval01) (Icc 0 t) :=
      (hc.continuousOn_derivWithin uniqueDiffOn_unitInterval01 le_rfl).mono
        (by rw [unitInterval01_def]; exact Icc_subset_Icc_right ht'.2)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.1 hc_cont _
      (hd_cont.intervalIntegrable_of_Icc ht'.1)
    intro s hs
    have hnhds : unitInterval01 ∈ 𝓝 s := by
      rw [unitInterval01_def]
      exact Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht'.2)
    have hdiff : DifferentiableAt ℝ c s :=
      (hc.differentiableOn one_ne_zero s (mem_of_mem_nhds hnhds)).differentiableAt hnhds
    rw [derivWithin_of_mem_nhds hnhds]
    exact hdiff.hasDerivAt

/-- Reconstructing a $C^1$ immersion via `invSrvt (srvt c)` yields the curve normalised to unit
length and anchored at the origin. -/
theorem invSrvt_srvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : IsC1Immersion d c)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    invSrvt (srvt c) t = (curveLength c)⁻¹ • (c t - c 0) := by
  have ht' := mem_unitInterval01_iff.mp ht
  rw [invSrvt_def]
  have hcongr : (∫ s in (0 : ℝ)..t, ‖srvt c s‖ • srvt c s) =
      ∫ s in (0 : ℝ)..t, (curveLength c)⁻¹ • derivWithin c unitInterval01 s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht'.1]
    exact fun s hs ↦ norm_srvt_smul_srvt hc (mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht'.2⟩)
  rw [hcongr, intervalIntegral.integral_smul,
    integral_derivWithin_unitInterval01_eq_sub (isC1Immersion_iff.mp hc).1 ht]

/-- `invSrvt (srvt c)` lies in the same pre-shape equivalence class as `c`. -/
theorem preShapeEquiv_invSrvt_srvt {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) :
    PreShapeEquiv (invSrvt (srvt c)) c := by
  have hL : 0 < curveLength c := curveLength_pos hc
  rw [preShapeEquiv_iff]
  refine ⟨curveLength c, c 0, hL, fun t ht ↦ ?_⟩
  rw [invSrvt_srvt hc ht, smul_smul, mul_inv_cancel₀ hL.ne', one_smul, sub_add_cancel]

/-- Derivative of `invSrvt q` on $[0, 1]$ for a continuous curve $q : [0, 1] \to \mathbb{R}^d$. -/
theorem contDiffOn_and_derivWithin_invSrvt {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq : ContinuousOn q unitInterval01) :
    ContDiffOn ℝ 1 (invSrvt q) unitInterval01 ∧
      ∀ t ∈ unitInterval01, derivWithin (invSrvt q) unitInterval01 t = ‖q t‖ • q t := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ‖q (clamp01 s)‖ • q (clamp01 s)
  have hq_clamp : Continuous fun s ↦ q (clamp01 s) :=
    hq.comp_continuous continuous_clamp01 clamp01_mem_unitInterval01
  have hg_cont : Continuous g := (continuous_norm.comp hq_clamp).smul hq_clamp
  let F : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hF_deriv : ∀ t, HasDerivAt F (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_deriv t).differentiableAt,
      by rw [show deriv F = g from funext fun t ↦ (hF_deriv t).deriv]; exact hg_cont⟩
  have heq : EqOn (invSrvt q) F unitInterval01 := by
    intro t ht
    have ht' := mem_unitInterval01_iff.mp ht
    rw [invSrvt_def]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht'.1]
    intro s hs
    have hsu : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht'.2⟩
    simp [g, clamp01_eq_self hsu]
  refine ⟨hF_c1.contDiffOn.congr heq, fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq (heq ht),
    ((hF_deriv t).differentiableAt).derivWithin (uniqueDiffOn_unitInterval01 t ht),
    (hF_deriv t).deriv]
  simp [g, clamp01_eq_self ht]

/-- For a continuous nowhere-vanishing map $q : [0, 1] \to \mathbb{R}^d$, `invSrvt q` is a $C^1$
immersion with arc length $\int_0^1 \lVert q(t)\rVert^2\,dt$. -/
theorem isC1Immersion_invSrvt {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cont : ContinuousOn q unitInterval01) (hq_nz : ∀ t ∈ unitInterval01, q t ≠ 0) :
    IsC1Immersion d (invSrvt q) ∧
      curveLength (invSrvt q) = ∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2 := by
  rcases contDiffOn_and_derivWithin_invSrvt hq_cont with ⟨hc1, hderiv⟩
  refine ⟨isC1Immersion_iff.mpr ⟨hc1, fun t ht ↦ ?_⟩, ?_⟩
  · rw [hderiv t ht]
    exact smul_ne_zero (norm_ne_zero_iff.mpr (hq_nz t ht)) (hq_nz t ht)
  · rw [curveLength_def]
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    intro t ht
    dsimp only
    rw [hderiv t ht, norm_smul, Real.norm_eq_abs, abs_norm]
    ring

/-- Right-inverse formula for `srvt (invSrvt q)` on $[0, 1]$ for continuous nowhere-vanishing
curves. -/
theorem srvt_invSrvt_of_nonzero {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cont : ContinuousOn q unitInterval01) (hq_nz : ∀ t ∈ unitInterval01, q t ≠ 0)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    srvt (invSrvt q) t = (Real.sqrt (∫ s in (0 : ℝ)..1, ‖q s‖ ^ 2))⁻¹ • q t := by
  rcases contDiffOn_and_derivWithin_invSrvt hq_cont with ⟨_, hderiv⟩
  rcases isC1Immersion_invSrvt hq_cont hq_nz with ⟨_, hlen⟩
  have hpos : 0 < ‖q t‖ := norm_pos_iff.mpr (hq_nz t ht)
  rw [srvt_def, hlen, hderiv t ht, norm_smul, Real.norm_eq_abs, abs_norm, ← sq,
    Real.sqrt_sq hpos.le, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Right-inverse property $Q(Q^{-1}(q)) = q$ on $[0, 1]$ for unit-$L^2$-norm continuous
nowhere-vanishing maps. -/
theorem srvt_invSrvt {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq_cont : ContinuousOn q unitInterval01) (hq_nz : ∀ t ∈ unitInterval01, q t ≠ 0)
    (hq_unit : (∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2) = 1) :
    IsC1Immersion d (invSrvt q) ∧ ∀ t ∈ unitInterval01, srvt (invSrvt q) t = q t := by
  refine ⟨(isC1Immersion_invSrvt hq_cont hq_nz).1, fun t ht ↦ ?_⟩
  rw [srvt_invSrvt_of_nonzero hq_cont hq_nz ht, hq_unit, Real.sqrt_one, inv_one, one_smul]

/-- Positive scaling and translation preserve $C^1$ immersions. -/
theorem IsC1Immersion.translate_scale {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) {lam : ℝ} (hlam : 0 < lam) (b : EuclideanSpace ℝ (Fin d)) :
    IsC1Immersion d (fun t ↦ lam • c t + b) := by
  rcases isC1Immersion_iff.mp hc with ⟨hc1, hcnz⟩
  refine isC1Immersion_iff.mpr ⟨(hc1.const_smul lam).add contDiffOn_const, fun t ht ↦ ?_⟩
  have hdiff : DifferentiableWithinAt ℝ c unitInterval01 t :=
    hc1.differentiableOn one_ne_zero t ht
  have hd : derivWithin (fun s ↦ lam • c s + b) unitInterval01 t =
      lam • derivWithin c unitInterval01 t :=
    ((hdiff.hasDerivWithinAt.const_smul lam).add_const b).derivWithin
      (uniqueDiffOn_unitInterval01 t ht)
  rw [hd]
  exact smul_ne_zero hlam.ne' (hcnz t ht)

/-- Positive scaling and translation leave the scaled SRVT unchanged on $[0, 1]$. -/
theorem srvt_translate_scale {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) {lam : ℝ} (hlam : 0 < lam) (b : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ unitInterval01) :
    srvt (fun s ↦ lam • c s + b) t = srvt c t := by
  rcases isC1Immersion_iff.mp hc with ⟨hc1, _⟩
  have hderiv : ∀ s ∈ unitInterval01,
      derivWithin (fun τ ↦ lam • c τ + b) unitInterval01 s =
        lam • derivWithin c unitInterval01 s := fun s hs ↦
    (((hc1.differentiableOn one_ne_zero s hs).hasDerivWithinAt.const_smul lam).add_const
      b).derivWithin (uniqueDiffOn_unitInterval01 s hs)
  have hlen : curveLength (fun s ↦ lam • c s + b) = lam * curveLength c := by
    rw [curveLength_def, curveLength_def, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    intro s hs
    dsimp only
    rw [hderiv s hs, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  rw [srvt_def, srvt_def, hlen, hderiv t ht, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
    Real.sqrt_mul hlam.le, Real.sqrt_mul hlam.le, smul_smul, smul_smul, smul_smul]
  congr 1
  calc (Real.sqrt lam * Real.sqrt (curveLength c))⁻¹ *
        (Real.sqrt lam * Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ * lam
    _ = ((Real.sqrt lam) ^ 2)⁻¹ * lam *
          ((Real.sqrt (curveLength c))⁻¹ * (Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹) := by
          ring
    _ = (Real.sqrt (curveLength c))⁻¹ * (Real.sqrt ‖derivWithin c unitInterval01 t‖)⁻¹ := by
          rw [Real.sq_sqrt hlam.le, inv_mul_cancel₀ hlam.ne', one_mul]

/-- Translation and positive scale invariance of the SRV distance. -/
theorem srvDist_translate_scale {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin d)) :
    srvDist (fun t ↦ lam₁ • c₁ t + b₁) (fun t ↦ lam₂ • c₂ t + b₂) = srvDist c₁ c₂ := by
  rw [srvDist_def, srvDist_def, srvInner_def, srvInner_def]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_zero_one]
  intro t ht
  dsimp only
  rw [srvt_translate_scale hc₁ hlam₁ b₁ ht, srvt_translate_scale hc₂ hlam₂ b₂ ht]

/-- Invariance of `srvDist` under `PreShapeEquiv` on both arguments. -/
theorem srvDist_congr_preShapeEquiv {d : ℕ} {c₁ c₁' c₂ c₂' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (heq₁ : PreShapeEquiv c₁ c₁') (heq₂ : PreShapeEquiv c₂ c₂') :
    srvDist c₁' c₂' = srvDist c₁ c₂ := by
  rcases preShapeEquiv_iff.mp heq₁ with ⟨lam₁, b₁, hlam₁, h₁⟩
  rcases preShapeEquiv_iff.mp heq₂ with ⟨lam₂, b₂, hlam₂, h₂⟩
  rw [srvDist_congr h₁ h₂]
  exact srvDist_translate_scale hc₁ hc₂ hlam₁ hlam₂ b₁ b₂

/-- The SRV distance between two $C^1$ immersions vanishes if and only if they differ by a
positive scaling and translation on $[0, 1]$. -/
theorem srvDist_eq_zero_iff_preShapeEquiv {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    srvDist c₁ c₂ = 0 ↔ PreShapeEquiv c₁ c₂ := by
  refine ⟨fun hdist ↦ ?_, fun heq ↦ ?_⟩
  · have habs := abs_le.mp (abs_srvInner_le_one hc₁ hc₂)
    rw [srvDist_def, Real.arccos_eq_zero] at hdist
    have hinner : srvInner c₁ c₂ = 1 := le_antisymm habs.2 hdist
    have hint0 : (∫ t in (0 : ℝ)..1, ‖(1 : ℝ) • srvt c₁ t + (-1 : ℝ) • srvt c₂ t‖ ^ 2) = 0 := by
      rw [integral_norm_smul_add_smul_sq (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) 1 (-1),
        srvt_l2_norm_sq hc₁, srvt_l2_norm_sq hc₂, ← srvInner_def, hinner]
      ring
    have hdiff_cont : ContinuousOn
        (fun t ↦ ‖(1 : ℝ) • srvt c₁ t + (-1 : ℝ) • srvt c₂ t‖ ^ 2) unitInterval01 :=
      (continuous_norm.pow 2).comp_continuousOn
        (((continuousOn_srvt hc₁).const_smul (1 : ℝ)).add
          ((continuousOn_srvt hc₂).const_smul (-1 : ℝ)))
    have hq_eq : EqOn (srvt c₁) (srvt c₂) unitInterval01 := by
      intro t ht
      have h0 := eq_zero_on_unitInterval01_of_integral_eq_zero hdiff_cont
        (fun _ _ ↦ sq_nonneg _) hint0 t ht
      have hsub : srvt c₁ t - srvt c₂ t = 0 := by
        simpa [sub_eq_add_neg] using norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      exact sub_eq_zero.mp hsub
    have hL₁ : 0 < curveLength c₁ := curveLength_pos hc₁
    have hL₂ : 0 < curveLength c₂ := curveLength_pos hc₂
    rw [preShapeEquiv_iff]
    refine ⟨curveLength c₂ / curveLength c₁, c₂ 0 - (curveLength c₂ / curveLength c₁) • c₁ 0,
      div_pos hL₂ hL₁, fun t ht ↦ ?_⟩
    have ht' := mem_unitInterval01_iff.mp ht
    have hinv_eq : invSrvt (srvt c₁) t = invSrvt (srvt c₂) t := by
      rw [invSrvt_def, invSrvt_def]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht'.1]
      intro s hs
      dsimp only
      rw [hq_eq (mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht'.2⟩)]
    rw [invSrvt_srvt hc₁ ht, invSrvt_srvt hc₂ ht] at hinv_eq
    have hmul := congrArg (fun v ↦ curveLength c₂ • v) hinv_eq
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hL₂.ne', one_smul, ← div_eq_mul_inv, smul_sub] at hmul
    calc c₂ t = (c₂ t - c₂ 0) + c₂ 0 := (sub_add_cancel _ _).symm
      _ = ((curveLength c₂ / curveLength c₁) • c₁ t -
            (curveLength c₂ / curveLength c₁) • c₁ 0) + c₂ 0 := by rw [← hmul]
      _ = (curveLength c₂ / curveLength c₁) • c₁ t +
            (c₂ 0 - (curveLength c₂ / curveLength c₁) • c₁ 0) := by abel
  · have hrefl : PreShapeEquiv c₁ c₁ :=
      preShapeEquiv_iff.mpr ⟨1, 0, one_pos, fun t _ ↦ by simp⟩
    rw [srvDist_congr_preShapeEquiv hc₁ hc₁ hrefl heq]
    exact srvDist_self hc₁

/-- Triangle inequality for the SRV distance on $C^1$ immersions. -/
theorem srvDist_triangle {d : ℕ} {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) (hc₃ : IsC1Immersion d c₃) :
    srvDist c₁ c₃ ≤ srvDist c₁ c₂ + srvDist c₂ c₃ := by
  let θ₁₂ := srvDist c₁ c₂
  let θ₂₃ := srvDist c₂ c₃
  have hθ₁₂_0 : 0 ≤ θ₁₂ := srvDist_nonneg c₁ c₂
  have hθ₂₃_0 : 0 ≤ θ₂₃ := srvDist_nonneg c₂ c₃
  by_cases hsum : Real.pi ≤ θ₁₂ + θ₂₃
  · exact (srvDist_le_pi c₁ c₃).trans hsum
  · push Not at hsum
    have hsin₁₂ : 0 ≤ Real.sin θ₁₂ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ₁₂_0 (srvDist_le_pi c₁ c₂)
    have hsin₂₃ : 0 ≤ Real.sin θ₂₃ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ₂₃_0 (srvDist_le_pi c₂ c₃)
    have hcos₁₂ : Real.cos θ₁₂ = srvInner c₁ c₂ := cos_srvDist hc₁ hc₂
    have hcos₂₃ : Real.cos θ₂₃ = srvInner c₂ c₃ := cos_srvDist hc₂ hc₃
    let u₁ : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ (1 : ℝ) • srvt c₁ t + (-Real.cos θ₁₂) • srvt c₂ t
    let u₃ : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ (1 : ℝ) • srvt c₃ t + (-Real.cos θ₂₃) • srvt c₂ t
    have hq₁ := continuousOn_srvt hc₁
    have hq₂ := continuousOn_srvt hc₂
    have hq₃ := continuousOn_srvt hc₃
    have hu₁_cont : ContinuousOn u₁ unitInterval01 :=
      (hq₁.const_smul (1 : ℝ)).add (hq₂.const_smul (-Real.cos θ₁₂))
    have hu₃_cont : ContinuousOn u₃ unitInterval01 :=
      (hq₃.const_smul (1 : ℝ)).add (hq₂.const_smul (-Real.cos θ₂₃))
    have hu₁_sq : (∫ t in (0 : ℝ)..1, ‖u₁ t‖ ^ 2) = Real.sin θ₁₂ ^ 2 := by
      rw [integral_norm_smul_add_smul_sq hq₁ hq₂ 1 (-Real.cos θ₁₂), srvt_l2_norm_sq hc₁,
        srvt_l2_norm_sq hc₂, ← srvInner_def, ← hcos₁₂]
      linear_combination -(Real.sin_sq_add_cos_sq θ₁₂)
    have hu₃_sq : (∫ t in (0 : ℝ)..1, ‖u₃ t‖ ^ 2) = Real.sin θ₂₃ ^ 2 := by
      rw [integral_norm_smul_add_smul_sq hq₃ hq₂ 1 (-Real.cos θ₂₃), srvt_l2_norm_sq hc₃,
        srvt_l2_norm_sq hc₂, ← srvInner_def, srvInner_comm c₃ c₂, ← hcos₂₃]
      linear_combination -(Real.sin_sq_add_cos_sq θ₂₃)
    have hu₁₃ : (∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) =
        srvInner c₁ c₃ - Real.cos θ₁₂ * Real.cos θ₂₃ := by
      have hq₁' : ContinuousOn (srvt c₁) (Icc 0 1) := by rwa [← unitInterval01_def]
      have hq₂' : ContinuousOn (srvt c₂) (Icc 0 1) := by rwa [← unitInterval01_def]
      have hq₃' : ContinuousOn (srvt c₃) (Icc 0 1) := by rwa [← unitInterval01_def]
      have hi₁₃ : IntervalIntegrable (fun t ↦ ⟪srvt c₁ t, srvt c₃ t⟫_ℝ) volume 0 1 :=
        (hq₁'.inner hq₃').intervalIntegrable_of_Icc zero_le_one
      have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) volume 0 1 :=
        (hq₁'.inner hq₂').intervalIntegrable_of_Icc zero_le_one
      have hi₃₂ : IntervalIntegrable (fun t ↦ ⟪srvt c₃ t, srvt c₂ t⟫_ℝ) volume 0 1 :=
        (hq₃'.inner hq₂').intervalIntegrable_of_Icc zero_le_one
      have hi_q₂ : IntervalIntegrable (fun t ↦ ‖srvt c₂ t‖ ^ 2) volume 0 1 :=
        ((continuous_norm.pow 2).comp_continuousOn hq₂').intervalIntegrable_of_Icc zero_le_one
      have hpt : (∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) =
          ∫ t in (0 : ℝ)..1,
            ((⟪srvt c₁ t, srvt c₃ t⟫_ℝ - Real.cos θ₂₃ * ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) -
              (Real.cos θ₁₂ * ⟪srvt c₃ t, srvt c₂ t⟫_ℝ -
                (Real.cos θ₁₂ * Real.cos θ₂₃) * ‖srvt c₂ t‖ ^ 2)) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [u₁, u₃, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm (srvt c₂ t) (srvt c₃ t),
          real_inner_self_eq_norm_sq]
        ring
      rw [hpt,
        intervalIntegral.integral_sub (hi₁₃.sub (hi₁₂.const_mul _))
          ((hi₃₂.const_mul _).sub (hi_q₂.const_mul _)),
        intervalIntegral.integral_sub hi₁₃ (hi₁₂.const_mul _),
        intervalIntegral.integral_sub (hi₃₂.const_mul _) (hi_q₂.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, srvt_l2_norm_sq hc₂, ← srvInner_def, ← srvInner_def,
        ← srvInner_def, srvInner_comm c₃ c₂, ← hcos₁₂, ← hcos₂₃]
      ring
    have hkey : -Real.sin θ₁₂ * Real.sin θ₂₃ ≤ ∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ := by
      rcases eq_or_lt_of_le hsin₁₂ with h0 | hpos₁₂
      · rw [← h0] at hu₁_sq ⊢
        have hu₁_zero : ∀ t ∈ unitInterval01, u₁ t = 0 := fun t ht ↦
          norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_unitInterval01_of_integral_eq_zero
            ((continuous_norm.pow 2).comp_continuousOn hu₁_cont) (fun _ _ ↦ sq_nonneg _)
            (by simpa using hu₁_sq) t ht))
        have hint0 : (∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_zero_one]
          exact fun t ht ↦ by simp [hu₁_zero t ht]
        simp [hint0]
      · rcases eq_or_lt_of_le hsin₂₃ with h0 | hpos₂₃
        · rw [← h0] at hu₃_sq ⊢
          have hu₃_zero : ∀ t ∈ unitInterval01, u₃ t = 0 := fun t ht ↦
            norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_unitInterval01_of_integral_eq_zero
              ((continuous_norm.pow 2).comp_continuousOn hu₃_cont) (fun _ _ ↦ sq_nonneg _)
              (by simpa using hu₃_sq) t ht))
          have hint0 : (∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            rw [uIcc_zero_one]
            exact fun t ht ↦ by simp [hu₃_zero t ht]
          simp [hint0]
        · have hcomb_nonneg : 0 ≤
              ∫ t in (0 : ℝ)..1, ‖Real.sin θ₂₃ • u₁ t + Real.sin θ₁₂ • u₃ t‖ ^ 2 :=
            intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
          rw [integral_norm_smul_add_smul_sq hu₁_cont hu₃_cont (Real.sin θ₂₃) (Real.sin θ₁₂),
            hu₁_sq, hu₃_sq] at hcomb_nonneg
          have hfact : Real.sin θ₂₃ ^ 2 * Real.sin θ₁₂ ^ 2 +
              2 * Real.sin θ₂₃ * Real.sin θ₁₂ * (∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) +
              Real.sin θ₁₂ ^ 2 * Real.sin θ₂₃ ^ 2 =
              (Real.sin θ₁₂ * Real.sin θ₂₃ + ∫ t in (0 : ℝ)..1, ⟪u₁ t, u₃ t⟫_ℝ) *
                (2 * (Real.sin θ₁₂ * Real.sin θ₂₃)) := by ring
          rw [hfact] at hcomb_nonneg
          have hsum_nn := nonneg_of_mul_nonneg_left hcomb_nonneg (by positivity)
          linarith
    have hcos_le : Real.cos (θ₁₂ + θ₂₃) ≤ srvInner c₁ c₃ := by
      rw [Real.cos_add]
      linarith [hu₁₃, hkey]
    calc srvDist c₁ c₃ = Real.arccos (srvInner c₁ c₃) := srvDist_def c₁ c₃
      _ ≤ Real.arccos (Real.cos (θ₁₂ + θ₂₃)) := Real.arccos_le_arccos hcos_le
      _ = θ₁₂ + θ₂₃ := Real.arccos_cos (add_nonneg hθ₁₂_0 hθ₂₃_0) hsum.le

/-- Quotient SRV distance on `PreShapeSpace d`. -/
def preShapeDist {d : ℕ} : PreShapeSpace d → PreShapeSpace d → ℝ :=
  Quotient.lift₂ (fun c₁ c₂ : ImmersionCurve d ↦ srvDist c₁.1 c₂.1) fun c₁ c₂ _ _ h₁ h₂ ↦
    (srvDist_congr_preShapeEquiv c₁.2 c₂.2
      (preShapeSetoid_rel_iff.mp h₁) (preShapeSetoid_rel_iff.mp h₂)).symm

@[simp]
theorem preShapeDist_mk {d : ℕ} (c₁ c₂ : ImmersionCurve d) :
    preShapeDist (⟦c₁⟧ : PreShapeSpace d) ⟦c₂⟧ = srvDist c₁.1 c₂.1 := by
  rfl

/-- Metric space structure on the pre-shape space $\mathrm{Imm}(I; \mathbb{R}^d) / G$. -/
scoped instance instMetricSpacePreShapeSpace (d : ℕ) : MetricSpace (PreShapeSpace d) where
  dist := preShapeDist
  dist_self := Quotient.ind fun c ↦ by rw [preShapeDist_mk]; exact srvDist_self c.2
  dist_comm := Quotient.ind₂ fun c₁ c₂ ↦ by
    rw [preShapeDist_mk, preShapeDist_mk]; exact srvDist_comm _ _
  dist_triangle := Quotient.ind₂ fun c₁ c₂ ↦ Quotient.ind fun c₃ ↦ by
    rw [preShapeDist_mk, preShapeDist_mk, preShapeDist_mk]
    exact srvDist_triangle c₁.2 c₂.2 c₃.2
  eq_of_dist_eq_zero {x y} :=
    Quotient.ind₂ (fun c₁ c₂ h ↦ by
      rw [preShapeDist_mk] at h
      exact Quotient.sound (preShapeSetoid_rel_iff.mpr
        ((srvDist_eq_zero_iff_preShapeEquiv c₁.2 c₂.2).mp h))) x y

open scoped Papers.arxiv_2103_16537 in
@[simp]
theorem dist_preShapeSpace_mk {d : ℕ} (c₁ c₂ : ImmersionCurve d) :
    dist (⟦c₁⟧ : PreShapeSpace d) ⟦c₂⟧ = srvDist c₁.1 c₂.1 := by
  rfl

/-- Non-negative non-collinearity of two SRVTs on $[0, 1]$: no non-trivial non-negative linear
combination vanishes. -/
def NonnegNoncollinearOn01 {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ unitInterval01, ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), 0 < a + b → a • q₁ t + b • q₂ t ≠ 0

/-- Definitional unfolding of `NonnegNoncollinearOn01`. -/
theorem nonnegNoncollinearOn01_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    NonnegNoncollinearOn01 q₁ q₂ =
      (∀ t ∈ unitInterval01, ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), 0 < a + b →
        a • q₁ t + b • q₂ t ≠ 0) := by rfl

@[simp]
theorem nonnegNoncollinearOn01_iff {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} :
    NonnegNoncollinearOn01 q₁ q₂ ↔
      ∀ t ∈ unitInterval01, ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), 0 < a + b →
        a • q₁ t + b • q₂ t ≠ 0 := by rfl

private lemma slerpWeight_nonneg_and_sum_pos {θ τ : ℝ} (hθ₀ : 0 ≤ θ) (hθpi : θ < Real.pi)
    (hτ : τ ∈ unitInterval01) :
    0 ≤ slerpWeight θ (1 - τ) ∧ 0 ≤ slerpWeight θ τ ∧
      0 < slerpWeight θ (1 - τ) + slerpWeight θ τ := by
  have hτ' := mem_unitInterval01_iff.mp hτ
  rcases eq_or_lt_of_le hθ₀ with rfl | hθpos
  · simp only [slerpWeight_def, Real.sin_zero, ↓reduceIte]
    exact ⟨by linarith, hτ'.1, by linarith⟩
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθpi
    simp only [slerpWeight_of_sin_ne_zero hsin.ne']
    have h1 : 0 ≤ Real.sin ((1 - τ) * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hθpos.le)
        (by nlinarith [Real.pi_pos])
    have h2 : 0 ≤ Real.sin (τ * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hτ'.1 hθpos.le)
        (by nlinarith [Real.pi_pos])
    refine ⟨div_nonneg h1 hsin.le, div_nonneg h2 hsin.le, ?_⟩
    rcases eq_or_lt_of_le hτ'.1 with rfl | hτpos
    · have : Real.sin ((1 - 0) * θ) / Real.sin θ = 1 := by simp [div_self hsin.ne']
      linarith [div_nonneg h2 hsin.le]
    · have hτsin : 0 < Real.sin (τ * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hτpos hθpos) (by nlinarith)
      exact add_pos_of_nonneg_of_pos (div_nonneg h1 hsin.le) (div_pos hτsin hsin)

private lemma slerpWeight_quad_eq_one {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθpi : θ < Real.pi) (τ : ℝ) :
    slerpWeight θ (1 - τ) ^ 2 +
      2 * slerpWeight θ (1 - τ) * slerpWeight θ τ * Real.cos θ +
      slerpWeight θ τ ^ 2 = 1 := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθpos
  · simp only [slerpWeight_def, Real.sin_zero, ↓reduceIte, Real.cos_zero]
    ring
  · have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hθpi).ne'
    simp only [slerpWeight_of_sin_ne_zero hsin]
    rw [show (1 - τ) * θ = θ - τ * θ by ring, Real.sin_sub]
    field_simp [hsin]
    linear_combination
      (Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq (τ * θ) -
      (Real.sin (τ * θ) ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Under $\mathrm{dist}(c_1, c_2) < \pi$ and non-negative non-collinearity of $Q(c_1), Q(c_2)$,
every interpolant `preShapeGeodesicCurve c₁ c₂ τ` ($\tau \in [0, 1]$) is a $C^1$ immersion with
SRVT $w(1 - \tau) Q(c_1) + w(\tau) Q(c_2)$. -/
theorem isC1Immersion_preShapeGeodesicCurve {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hdist : srvDist c₁ c₂ < Real.pi)
    (hncol : NonnegNoncollinearOn01 (srvt c₁) (srvt c₂))
    {τ : ℝ} (hτ : τ ∈ unitInterval01) :
    IsC1Immersion d (preShapeGeodesicCurve c₁ c₂ τ) ∧
      ∀ t ∈ unitInterval01,
        srvt (preShapeGeodesicCurve c₁ c₂ τ) t =
          slerpWeight (srvDist c₁ c₂) (1 - τ) • srvt c₁ t +
            slerpWeight (srvDist c₁ c₂) τ • srvt c₂ t := by
  let θ := srvDist c₁ c₂
  let w₁ := slerpWeight θ (1 - τ)
  let w₂ := slerpWeight θ τ
  let qτ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ w₁ • srvt c₁ t + w₂ • srvt c₂ t
  rcases slerpWeight_nonneg_and_sum_pos (srvDist_nonneg c₁ c₂) hdist hτ with ⟨hw₁, hw₂, hwsum⟩
  have hqτ_cont : ContinuousOn qτ unitInterval01 :=
    ((continuousOn_srvt hc₁).const_smul w₁).add ((continuousOn_srvt hc₂).const_smul w₂)
  have hqτ_nz : ∀ t ∈ unitInterval01, qτ t ≠ 0 :=
    fun t ht ↦ nonnegNoncollinearOn01_iff.mp hncol t ht w₁ hw₁ w₂ hw₂ hwsum
  have hqτ_unit : (∫ t in (0 : ℝ)..1, ‖qτ t‖ ^ 2) = 1 := by
    rw [integral_norm_smul_add_smul_sq (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) w₁ w₂,
      srvt_l2_norm_sq hc₁, srvt_l2_norm_sq hc₂, ← srvInner_def, ← cos_srvDist hc₁ hc₂]
    simpa [w₁, w₂, θ, mul_assoc] using slerpWeight_quad_eq_one (srvDist_nonneg c₁ c₂) hdist τ
  rw [preShapeGeodesicCurve_def]
  exact srvt_invSrvt hqτ_cont hqτ_nz hqτ_unit

/-- Left geodesic distance identity $\mathrm{dist}(c_1, c_\tau) = \tau\,\mathrm{dist}(c_1, c_2)$
along `preShapeGeodesicCurve`. -/
theorem srvDist_left_preShapeGeodesicCurve {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hdist : srvDist c₁ c₂ < Real.pi)
    (hncol : NonnegNoncollinearOn01 (srvt c₁) (srvt c₂))
    {τ : ℝ} (hτ : τ ∈ unitInterval01) :
    srvDist c₁ (preShapeGeodesicCurve c₁ c₂ τ) = τ * srvDist c₁ c₂ := by
  rcases isC1Immersion_preShapeGeodesicCurve hc₁ hc₂ hdist hncol hτ with ⟨_, hsrvt⟩
  let θ := srvDist c₁ c₂
  have hθ₀ : 0 ≤ θ := srvDist_nonneg c₁ c₂
  have hq₁ : ContinuousOn (srvt c₁) (Icc 0 1) := by
    rw [← unitInterval01_def]; exact continuousOn_srvt hc₁
  have hq₂ : ContinuousOn (srvt c₂) (Icc 0 1) := by
    rw [← unitInterval01_def]; exact continuousOn_srvt hc₂
  have hi₁ : IntervalIntegrable (fun t ↦ ‖srvt c₁ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₁).intervalIntegrable_of_Icc zero_le_one
  have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) volume 0 1 :=
    (hq₁.inner hq₂).intervalIntegrable_of_Icc zero_le_one
  have hinner : srvInner c₁ (preShapeGeodesicCurve c₁ c₂ τ) = Real.cos (τ * θ) := by
    rw [srvInner_def]
    have hpt : (∫ t in (0 : ℝ)..1, ⟪srvt c₁ t, srvt (preShapeGeodesicCurve c₁ c₂ τ) t⟫_ℝ) =
        ∫ t in (0 : ℝ)..1,
          (slerpWeight θ (1 - τ) * ‖srvt c₁ t‖ ^ 2 +
            slerpWeight θ τ * ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_zero_one]
      intro t ht
      dsimp only
      rw [hsrvt t ht, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [hpt, intervalIntegral.integral_add (hi₁.const_mul _) (hi₁₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      srvt_l2_norm_sq hc₁, ← srvInner_def, ← cos_srvDist hc₁ hc₂]
    rcases eq_or_lt_of_le hθ₀ with h0 | hθpos
    · simp [θ, ← h0, slerpWeight_def]
    · have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hdist).ne'
      simp only [slerpWeight_of_sin_ne_zero hsin]
      rw [show (1 - τ) * θ = θ - τ * θ by ring, Real.sin_sub]
      field_simp [hsin]
      ring
  rw [srvDist_def, hinner]
  have hτ' := mem_unitInterval01_iff.mp hτ
  exact Real.arccos_cos (mul_nonneg hτ'.1 hθ₀) (by nlinarith [Real.pi_pos])

/-- Right geodesic distance identity
$\mathrm{dist}(c_\tau, c_2) = (1 - \tau)\,\mathrm{dist}(c_1, c_2)$ along
`preShapeGeodesicCurve`. -/
theorem srvDist_right_preShapeGeodesicCurve {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hdist : srvDist c₁ c₂ < Real.pi)
    (hncol : NonnegNoncollinearOn01 (srvt c₁) (srvt c₂))
    {τ : ℝ} (hτ : τ ∈ unitInterval01) :
    srvDist (preShapeGeodesicCurve c₁ c₂ τ) c₂ = (1 - τ) * srvDist c₁ c₂ := by
  rcases isC1Immersion_preShapeGeodesicCurve hc₁ hc₂ hdist hncol hτ with ⟨_, hsrvt⟩
  let θ := srvDist c₁ c₂
  have hθ₀ : 0 ≤ θ := srvDist_nonneg c₁ c₂
  have hq₁ : ContinuousOn (srvt c₁) (Icc 0 1) := by
    rw [← unitInterval01_def]; exact continuousOn_srvt hc₁
  have hq₂ : ContinuousOn (srvt c₂) (Icc 0 1) := by
    rw [← unitInterval01_def]; exact continuousOn_srvt hc₂
  have hi₂ : IntervalIntegrable (fun t ↦ ‖srvt c₂ t‖ ^ 2) volume 0 1 :=
    ((continuous_norm.pow 2).comp_continuousOn hq₂).intervalIntegrable_of_Icc zero_le_one
  have hi₁₂ : IntervalIntegrable (fun t ↦ ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) volume 0 1 :=
    (hq₁.inner hq₂).intervalIntegrable_of_Icc zero_le_one
  have hinner : srvInner (preShapeGeodesicCurve c₁ c₂ τ) c₂ = Real.cos ((1 - τ) * θ) := by
    rw [srvInner_def]
    have hpt : (∫ t in (0 : ℝ)..1, ⟪srvt (preShapeGeodesicCurve c₁ c₂ τ) t, srvt c₂ t⟫_ℝ) =
        ∫ t in (0 : ℝ)..1,
          (slerpWeight θ (1 - τ) * ⟪srvt c₁ t, srvt c₂ t⟫_ℝ +
            slerpWeight θ τ * ‖srvt c₂ t‖ ^ 2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_zero_one]
      intro t ht
      dsimp only
      rw [hsrvt t ht, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hpt, intervalIntegral.integral_add (hi₁₂.const_mul _) (hi₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      srvt_l2_norm_sq hc₂, ← srvInner_def, ← cos_srvDist hc₁ hc₂]
    rcases eq_or_lt_of_le hθ₀ with h0 | hθpos
    · simp [θ, ← h0, slerpWeight_def]
    · have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hdist).ne'
      simp only [slerpWeight_of_sin_ne_zero hsin]
      have hcos_id : Real.sin ((1 - τ) * θ) * Real.cos θ + Real.sin (τ * θ) =
          Real.sin θ * Real.cos ((1 - τ) * θ) := by
        rw [show τ * θ = θ - (1 - τ) * θ by ring, Real.sin_sub]
        ring
      field_simp [hsin]
      exact hcos_id
  rw [srvDist_def, hinner]
  have hτ' := mem_unitInterval01_iff.mp hτ
  exact Real.arccos_cos (mul_nonneg (by linarith) hθ₀) (by nlinarith [Real.pi_pos])

/-- Sharpness witness for pre-shape geodesics: there exist $C^1$ immersions $c_1, c_2$ in
$\mathbb{R}^2$ with $\mathrm{dist}(c_1, c_2) < \pi$ and $Q(c_1)(t) \neq -Q(c_2)(t)$ for all
$t \in [0, 1]$, yet for some $\tau_0 \in (0, 1)$ the interpolant
`preShapeGeodesicCurve c₁ c₂ τ₀` fails to be an immersion because its velocity vanishes at
$t = 0$. -/
theorem exists_preShapeGeodesicCurve_not_immersion :
    ∃ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsC1Immersion 2 c₁ ∧
      IsC1Immersion 2 c₂ ∧
      srvDist c₁ c₂ < Real.pi ∧
      (∀ t ∈ unitInterval01, srvt c₁ t ≠ -srvt c₂ t) ∧
      ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1, ¬ IsC1Immersion 2 (preShapeGeodesicCurve c₁ c₂ τ₀) := by
  let q₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 1 0
  let q₂_raw : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 (-2) (3 * t)
  let c₁ := invSrvt q₁
  let c₂ := invSrvt q₂_raw
  have hq₁_norm : ∀ t, ‖q₁ t‖ ^ 2 = 1 := by
    intro t
    rw [EuclideanSpace.norm_eq]
    simp [q₁, Fin.sum_univ_two]
  have hq₂_norm : ∀ t, ‖q₂_raw t‖ ^ 2 = 4 + 9 * t ^ 2 := by
    intro t
    have hnonneg : 0 ≤ (-2 : ℝ) ^ 2 + (3 * t) ^ 2 := by positivity
    rw [EuclideanSpace.norm_eq]
    simp only [q₂_raw, Fin.sum_univ_two, vec2_zero_apply, vec2_one_apply, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt hnonneg]
    ring
  have hq₁_cont : ContinuousOn q₁ unitInterval01 := continuous_const.continuousOn
  have hq₂_cont : ContinuousOn q₂_raw unitInterval01 := by
    have heq : q₂_raw = fun t : ℝ ↦ (-2 : ℝ) • vec2 1 0 + (3 * t) • vec2 0 1 := by
      ext t i
      fin_cases i <;> simp [q₂_raw]
    rw [heq]
    exact (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn
  have hq₁_nz : ∀ t ∈ unitInterval01, q₁ t ≠ 0 := by
    intro t _ h0
    have := congrArg (fun v ↦ v 0) h0
    simp [q₁] at this
  have hq₂_nz : ∀ t ∈ unitInterval01, q₂_raw t ≠ 0 := by
    intro t _ h0
    have := congrArg (fun v ↦ v 0) h0
    simp [q₂_raw] at this
  have hq₁_unit : (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) = 1 := by simp [hq₁_norm]
  have hq₂_int : (∫ t in (0 : ℝ)..1, ‖q₂_raw t‖ ^ 2) = 7 := by
    have hderiv : ∀ t, HasDerivAt (fun s : ℝ ↦ 4 * s + 3 * s ^ 3) (4 + 9 * t ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 4 * s) (4 * 1) t := (hasDerivAt_id t).const_mul 4
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 3) (3 * ((3 : ℕ) * t ^ (3 - 1))) t :=
        (hasDerivAt_pow 3 t).const_mul 3
      convert h1.add h2 using 1
      ring
    simp_rw [hq₂_norm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)]
    norm_num
  rcases srvt_invSrvt hq₁_cont hq₁_nz hq₁_unit with ⟨hc₁, hsrvt₁⟩
  have hc₂ : IsC1Immersion 2 c₂ := (isC1Immersion_invSrvt hq₂_cont hq₂_nz).1
  have hsrvt₂ : ∀ t ∈ unitInterval01, srvt c₂ t = (Real.sqrt 7)⁻¹ • q₂_raw t := by
    intro t ht
    rw [srvt_invSrvt_of_nonzero hq₂_cont hq₂_nz ht, hq₂_int]
  have hinner : srvInner c₁ c₂ = -2 / Real.sqrt 7 := by
    rw [srvInner_def]
    have hpt : (∫ t in (0 : ℝ)..1, ⟪srvt c₁ t, srvt c₂ t⟫_ℝ) =
        ∫ _ in (0 : ℝ)..1, (-2 / Real.sqrt 7) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_zero_one]
      intro t ht
      dsimp only [c₁, c₂]
      rw [hsrvt₁ t ht, hsrvt₂ t ht, real_inner_smul_right, PiLp.inner_apply]
      simp only [q₁, q₂_raw, Fin.sum_univ_two, vec2_zero_apply, vec2_one_apply, RCLike.inner_apply,
        conj_trivial]
      ring
    rw [hpt]
    simp
  have hsqrt7_gt_2 : (2 : ℝ) < Real.sqrt 7 := by
    have h2eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [h2eq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt7_pos : 0 < Real.sqrt 7 := by linarith
  have hdist_lt_pi : srvDist c₁ c₂ < Real.pi := by
    rw [srvDist_def, Real.arccos_lt_pi, hinner, lt_div_iff₀ hsqrt7_pos]
    linarith
  have hdist_pos : 0 < srvDist c₁ c₂ := by
    rw [srvDist_def, Real.arccos_pos, hinner]
    linarith [div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hsqrt7_pos]
  have hnot_neg : ∀ t ∈ unitInterval01, srvt c₁ t ≠ -srvt c₂ t := by
    intro t ht heq
    have ht' := mem_unitInterval01_iff.mp ht
    change srvt (invSrvt q₁) t = -srvt c₂ t at heq
    rw [hsrvt₁ t ht, hsrvt₂ t ht] at heq
    rcases eq_or_lt_of_le ht'.1 with rfl | htpos
    · have h0 := congrArg (fun v ↦ v 0) heq
      simp only [q₁, q₂_raw, PiLp.neg_apply, PiLp.smul_apply, vec2_zero_apply, smul_eq_mul] at h0
      field_simp [hsqrt7_pos.ne'] at h0
      linarith
    · have h1 := congrArg (fun v ↦ v 1) heq
      simp only [q₁, q₂_raw, PiLp.neg_apply, PiLp.smul_apply, vec2_one_apply, smul_eq_mul] at h1
      linarith [show 0 < (Real.sqrt 7)⁻¹ * (3 * t) by positivity]
  let θ := srvDist c₁ c₂
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hdist_pos hdist_lt_pi
  let g : ℝ → ℝ := fun τ ↦
    slerpWeight θ (1 - τ) - (2 / Real.sqrt 7) * slerpWeight θ τ
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hw : Continuous fun τ : ℝ ↦ slerpWeight θ τ := by
      simp only [slerpWeight_of_sin_ne_zero hsin.ne']
      exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).div_const _
    exact ((hw.comp (continuous_const.sub continuous_id)).sub
      (continuous_const.mul hw)).continuousOn
  have hg0 : g 0 = 1 := by simp [g, slerpWeight_of_sin_ne_zero hsin.ne', div_self hsin.ne']
  have hg1 : g 1 = -(2 / Real.sqrt 7) := by
    simp [g, slerpWeight_of_sin_ne_zero hsin.ne', div_self hsin.ne']
  have h0_mem : (0 : ℝ) ∈ Ioo (g 1) (g 0) := by
    rw [hg0, hg1]
    exact ⟨neg_neg_of_pos (div_pos (by norm_num) hsqrt7_pos), zero_lt_one⟩
  rcases intermediate_value_Ioo' zero_le_one hg_cont h0_mem with ⟨τ₀, hτ₀, hgτ₀⟩
  refine ⟨c₁, c₂, hc₁, hc₂, hdist_lt_pi, hnot_neg, τ₀, hτ₀, fun himm ↦ ?_⟩
  let qτ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    slerpWeight θ (1 - τ₀) • srvt c₁ t + slerpWeight θ τ₀ • srvt c₂ t
  have hqτ₀_cont : ContinuousOn qτ₀ unitInterval01 :=
    ((continuousOn_srvt hc₁).const_smul (slerpWeight θ (1 - τ₀))).add
      ((continuousOn_srvt hc₂).const_smul (slerpWeight θ τ₀))
  have hderiv0 := (contDiffOn_and_derivWithin_invSrvt hqτ₀_cont).2 0 zero_mem_unitInterval01
  have hqτ₀_zero : qτ₀ 0 = 0 := by
    have hg_eq : slerpWeight θ (1 - τ₀) = (2 / Real.sqrt 7) * slerpWeight θ τ₀ :=
      sub_eq_zero.mp hgτ₀
    ext i
    fin_cases i
    · dsimp only [qτ₀, c₁]
      simp only [Fin.zero_eta, hsrvt₁ 0 zero_mem_unitInterval01, hsrvt₂ 0 zero_mem_unitInterval01,
        q₁, q₂_raw, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        vec2_zero_apply, smul_eq_mul, hg_eq]
      ring
    · dsimp only [qτ₀, c₁]
      simp [hsrvt₁ 0 zero_mem_unitInterval01, hsrvt₂ 0 zero_mem_unitInterval01, q₁, q₂_raw]
  rw [hqτ₀_zero, norm_zero, zero_smul] at hderiv0
  exact (isC1Immersion_iff.mp himm).2 0 zero_mem_unitInterval01
    (by simpa [preShapeGeodesicCurve_def, qτ₀, θ] using hderiv0)

end Papers.arxiv_2103_16537
