module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.MetricPreserving
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_08807.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hellinger Metrics on the Group of Diffeomorphisms of $[0, 1]$

Formalization of Section 2 of Yuly Billig,
*Time warping with Hellinger elasticity* (`arXiv:2603.08807v1`), under standard Lean axioms.

## Main declarations

* `hellingerSim`, `Diff01.sqrtDerivL2`, `Diff01.norm_sqrtDerivL2`, `Diff01.inner_sqrtDerivL2`,
  `Diff01.angle_sqrtDerivL2`: similarity $C(\alpha, \beta)$ and $L^2([0, 1])$ sphere embedding.
* `hellingerAngle`, `hellingerAngleMetricSpace`, `hellingerSin`, `hellingerHalfAngle`,
  `hellingerSinHalfAngle`, `hellingerDist`: Hellinger distances and `MetricSpace` instances.
* `metricSpaceOfSubadditive`, `metricSpaceOfSubadditiveMonotone`, `subadditiveCounterexampleF`,
  `not_triangle_of_subadditive_without_monotone`: Lemma 1 (via
  `PaperLib/Topology/MetricSpace/MetricPreserving.lean`) and necessity of monotonicity.
* `hellingerSim_comp_right`, `hellingerSim_eq_mul_inv_one`, `hellingerSim_one_eq_inv_one`:
  right-invariance and one-sided/inversion corollaries.

## Source correspondence

* Section 2, L97–104: `hellingerSim`, `Diff01.*sqrtDerivL2`, `hellingerAngle`,
  `hellingerAngleMetricSpace`.
* Section 2, Lemma 1 (`\label{distance}`, L107–111): `metricSpaceOfSubadditive*`,
  `not_triangle_of_subadditive_without_monotone`.
* Section 2, L113–121: `hellingerSin*`, `hellingerHalfAngle*`, `hellingerSinHalfAngle*`,
  `hellingerDist*`, `hellinger*MetricSpace*`.
* Section 2, Prop. 2 (`\label{invariance}`, L124–135), Cor. 3 (L137–139), Cor. 4 (`\label{hop}`,
  L141–149): `hellinger*_comp_right`, `hellinger*_eq_mul_inv_one`, `hellinger*_one_eq_inv_one`.

## Formalization notes

* Lemma 1 (`\label{distance}`, L107–111 of `arXiv:2603.08807v1`) omits monotonicity and
  zero-separation of $F$; `not_triangle_of_subadditive_without_monotone` exhibits a
  counterexample without monotonicity, while `metricSpaceOfSubadditive` proves the repaired claim.
-/

public section

namespace Papers.arxiv_2603_08807

open Set Filter Topology intervalIntegral
open scoped InnerProductSpace

/-! ### Hellinger similarity coefficient $C(\alpha, \beta)$ and $L^2([0, 1])$ embedding -/

/-- The Hellinger similarity coefficient
$C(\alpha, \beta) = \int_0^1 \sqrt{\alpha'(t)} \sqrt{\beta'(t)}\,dt$. -/
noncomputable def hellingerSim (α β : Diff01) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t)

/-- Unfolding lemma for `hellingerSim`. -/
theorem hellingerSim_def (α β : Diff01) :
    hellingerSim α β =
      ∫ t in (0 : ℝ)..1, Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t) := by rfl

private theorem intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]

private theorem continuousOn_sqrt_deriv01 (α : Diff01) :
    ContinuousOn (fun t => Real.sqrt (α.deriv01 t)) (Icc 0 1) :=
  Real.continuous_sqrt.comp_continuousOn α.continuousOn_deriv01

private theorem hasDerivAt_of_mem_Ioo (α : Diff01) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt α (α.deriv01 t) t :=
  (α.hasDerivWithinAt_deriv01 (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$ and $u \in [0, 1]$,
$\int_0^u \alpha'(t)\,dt = \alpha(u)$. -/
theorem integral_deriv01_eq_apply (α : Diff01) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..u, α.deriv01 t) = α u := by
  have hsub : uIcc (0 : ℝ) u ⊆ Icc 0 1 := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have h1 : (∫ t in (0 : ℝ)..u, α.deriv01 t) = α u - α 0 := by
    apply integral_eq_sub_of_hasDeriv_right α.continuous.continuousOn
    · intro x hx
      rw [min_eq_left hu.1, max_eq_right hu.1] at hx
      exact (hasDerivAt_of_mem_Ioo α ⟨hx.1, lt_of_lt_of_le hx.2 hu.2⟩).hasDerivWithinAt
    · exact (α.continuousOn_deriv01.mono hsub).intervalIntegrable
  rw [h1, α.map_zero, sub_zero]

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$, $\int_0^1 \alpha'(t)\,dt = 1$. -/
theorem integral_deriv01_eq_one (α : Diff01) : (∫ t in (0 : ℝ)..1, α.deriv01 t) = 1 := by
  rw [integral_deriv01_eq_apply α ⟨zero_le_one, le_refl 1⟩, α.map_one]

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$, $\int_0^1 (\sqrt{\alpha'(t)})^2\,dt = 1$. -/
theorem integral_sq_sqrt_deriv01_eq_one (α : Diff01) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (α.deriv01 t) ^ 2) = 1 := by
  have hcongr : EqOn (fun t => Real.sqrt (α.deriv01 t) ^ 2) α.deriv01 (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => Real.sq_sqrt (α.deriv01_nonneg ht)
  rw [integral_congr hcongr, integral_deriv01_eq_one]

/-- The $L^2$ distance identity $\int_0^1 (\sqrt{\alpha'(t)} - \sqrt{\beta'(t)})^2\,dt =
2 (1 - C(\alpha, \beta))$. -/
theorem integral_sub_sqrt_deriv01_sq (α β : Diff01) :
    (∫ t in (0 : ℝ)..1, (Real.sqrt (α.deriv01 t) - Real.sqrt (β.deriv01 t)) ^ 2) =
      2 * (1 - hellingerSim α β) := by
  have hα2 : IntervalIntegrable (fun t => Real.sqrt (α.deriv01 t) ^ 2)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc ((continuousOn_sqrt_deriv01 α).pow 2)
  have hβ2 : IntervalIntegrable (fun t => Real.sqrt (β.deriv01 t) ^ 2)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc ((continuousOn_sqrt_deriv01 β).pow 2)
  have hαβ : IntervalIntegrable (fun t => Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t))
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc
      ((continuousOn_sqrt_deriv01 α).mul (continuousOn_sqrt_deriv01 β))
  have hadd : IntervalIntegrable
      (fun t => Real.sqrt (α.deriv01 t) ^ 2 + Real.sqrt (β.deriv01 t) ^ 2)
      MeasureTheory.volume 0 1 := hα2.add hβ2
  have h2 : IntervalIntegrable
      (fun t => 2 * (Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t)))
      MeasureTheory.volume 0 1 := hαβ.const_mul 2
  have hexp : (fun t => (Real.sqrt (α.deriv01 t) - Real.sqrt (β.deriv01 t)) ^ 2) =
      fun t => (Real.sqrt (α.deriv01 t) ^ 2 + Real.sqrt (β.deriv01 t) ^ 2) -
        2 * (Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t)) := by ext t; ring
  rw [hexp, integral_sub hadd h2, integral_add hα2 hβ2, integral_const_mul,
      integral_sq_sqrt_deriv01_eq_one, integral_sq_sqrt_deriv01_eq_one, ← hellingerSim_def]
  ring

private theorem memLp_sqrt_deriv01 (α : Diff01) :
    MeasureTheory.MemLp (fun t => Real.sqrt (α.deriv01 t)) 2
      (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)) := by
  have hf : MeasureTheory.AEStronglyMeasurable (fun t => Real.sqrt (α.deriv01 t))
      (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)) :=
    (continuousOn_sqrt_deriv01 α).aestronglyMeasurable measurableSet_Icc
  have hsq : MeasureTheory.Integrable (fun t => Real.sqrt (α.deriv01 t) ^ 2)
      (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)) :=
    ((continuousOn_sqrt_deriv01 α).pow 2).integrableOn_Icc
  exact (MeasureTheory.memLp_two_iff_integrable_sq hf).mpr hsq

/-- For $\alpha \in \mathrm{Diff}([0, 1])$, the function $t \mapsto \sqrt{\alpha'(t)}$ as an
element of the Hilbert space $L^2([0, 1])$. -/
noncomputable def Diff01.sqrtDerivL2 (α : Diff01) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_sqrt_deriv01 α).toLp (fun t => Real.sqrt (α.deriv01 t))

/-- Almost everywhere equality between `α.sqrtDerivL2` and $t \mapsto \sqrt{\alpha'(t)}$ on
$[0, 1]$. -/
theorem Diff01.coeFn_sqrtDerivL2 (α : Diff01) :
    (α.sqrtDerivL2 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)]
      fun t => Real.sqrt (α.deriv01 t) :=
  MeasureTheory.MemLp.coeFn_toLp (memLp_sqrt_deriv01 α)

/-- The $L^2([0, 1])$ inner product of $\sqrt{\alpha'}$ and $\sqrt{\beta'}$ equals
$C(\alpha, \beta)$. -/
theorem Diff01.inner_sqrtDerivL2 (α β : Diff01) :
    ⟪α.sqrtDerivL2, β.sqrtDerivL2⟫_ℝ = hellingerSim α β := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => ⟪α.sqrtDerivL2 t, β.sqrtDerivL2 t⟫_ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)]
      fun t => Real.sqrt (α.deriv01 t) * Real.sqrt (β.deriv01 t) := by
    filter_upwards [α.coeFn_sqrtDerivL2, β.coeFn_sqrtDerivL2] with t htα htβ
    rw [htα, htβ, Real.inner_apply]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, hellingerSim_def]

/-- The Hellinger similarity coefficient is symmetric: $C(\alpha, \beta) = C(\beta, \alpha)$. -/
theorem hellingerSim_comm (α β : Diff01) :
    hellingerSim α β = hellingerSim β α := by simp only [hellingerSim_def, mul_comm]

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$, $C(\alpha, \alpha) = 1$. -/
@[simp]
theorem hellingerSim_self (α : Diff01) : hellingerSim α α = 1 := by
  rw [hellingerSim_def]
  have hcongr : EqOn (fun t => Real.sqrt (α.deriv01 t) * Real.sqrt (α.deriv01 t))
      α.deriv01 (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => Real.mul_self_sqrt (α.deriv01_nonneg ht)
  rw [integral_congr hcongr, integral_deriv01_eq_one]

/-- Every $\alpha \in \mathrm{Diff}([0, 1])$ maps to a unit vector $\sqrt{\alpha'}$ in
$L^2([0, 1])$. -/
theorem Diff01.norm_sqrtDerivL2 (α : Diff01) : ‖α.sqrtDerivL2‖ = 1 := by
  have hsq : ‖α.sqrtDerivL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Diff01.inner_sqrtDerivL2, hellingerSim_self]
  nlinarith [norm_nonneg α.sqrtDerivL2]

private theorem integral_pos_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t) : 0 < ∫ t in (0 : ℝ)..1, f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  have hle : (∫ t in (0 : ℝ)..1, f t₀) ≤ ∫ t in (0 : ℝ)..1, f t :=
    integral_mono_on zero_le_one intervalIntegrable_const
      (intervalIntegrable_of_continuousOn_Icc hf) hmin
  rw [integral_const, sub_zero, smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le (hpos t₀ ht₀) hle

private theorem eq_zero_of_integral_eq_zero_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hint : (∫ t in (0 : ℝ)..1, f t) = 0) : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  intro t₀ ht₀
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, f t
  have hF_zero : ∀ u ∈ Icc (0 : ℝ) 1, F u = 0 := fun u hu => by
    have h1 : IntervalIntegrable f MeasureTheory.volume 0 u :=
      (hf.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have h2 : IntervalIntegrable f MeasureTheory.volume u 1 :=
      (hf.mono (by rw [uIcc_of_le hu.2]; exact Icc_subset_Icc_left hu.1)).intervalIntegrable
    have hsum : F u + (∫ t in u..1, f t) = 0 := by
      rw [← hint]; exact integral_add_adjacent_intervals h1 h2
    have hnn1 : 0 ≤ F u := integral_nonneg hu.1 fun t ht => hnonneg t ⟨ht.1, le_trans ht.2 hu.2⟩
    have hnn2 : 0 ≤ ∫ t in u..1, f t :=
      integral_nonneg hu.2 fun t ht => hnonneg t ⟨le_trans hu.1 ht.1, ht.2⟩
    linarith
  have h2g : IntervalIntegrable f MeasureTheory.volume 0 t₀ :=
    (hf.mono (by rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2)).intervalIntegrable
  have h3g :=
    hf.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t₀
  have : Fact (t₀ ∈ Icc (0 : ℝ) 1) := ⟨ht₀⟩
  have hderiv1 : HasDerivWithinAt F (f t₀) (Icc 0 1) t₀ :=
    intervalIntegral.integral_hasDerivWithinAt_right h2g h3g (hf t₀ ht₀)
  have hderiv2 : HasDerivWithinAt F 0 (Icc 0 1) t₀ :=
    (hasDerivWithinAt_const t₀ (Icc 0 1) (0 : ℝ)).congr hF_zero (hF_zero t₀ ht₀)
  have hu := uniqueDiffOn_Icc zero_lt_one t₀ ht₀
  rw [← hderiv1.derivWithin hu, hderiv2.derivWithin hu]

/-- The Hellinger similarity coefficient is strictly positive: $0 < C(\alpha, \beta)$. -/
theorem hellingerSim_pos (α β : Diff01) : 0 < hellingerSim α β := by
  apply integral_pos_of_continuousOn
    ((continuousOn_sqrt_deriv01 α).mul (continuousOn_sqrt_deriv01 β))
  exact fun t ht =>
    mul_pos (Real.sqrt_pos.mpr (α.deriv01_pos ht)) (Real.sqrt_pos.mpr (β.deriv01_pos ht))

/-- The Hellinger similarity coefficient is non-negative: $0 \le C(\alpha, \beta)$. -/
theorem hellingerSim_nonneg (α β : Diff01) : 0 ≤ hellingerSim α β :=
  le_of_lt (hellingerSim_pos α β)

/-- The Hellinger similarity coefficient is bounded above by $1$: $C(\alpha, \beta) \le 1$. -/
theorem hellingerSim_le_one (α β : Diff01) : hellingerSim α β ≤ 1 := by
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt (α.deriv01 t) - Real.sqrt (β.deriv01 t)) ^ 2 :=
    integral_nonneg zero_le_one fun t _ => sq_nonneg _
  rw [integral_sub_sqrt_deriv01_sq] at h0; linarith

/-- $C(\alpha, \beta) = 1$ if and only if $\alpha = \beta$. -/
theorem hellingerSim_eq_one_iff (α β : Diff01) : hellingerSim α β = 1 ↔ α = β := by
  constructor
  · intro h
    have hint : (∫ t in (0 : ℝ)..1,
        (Real.sqrt (α.deriv01 t) - Real.sqrt (β.deriv01 t)) ^ 2) = 0 := by
      rw [integral_sub_sqrt_deriv01_sq, h, sub_self, mul_zero]
    have hzero := eq_zero_of_integral_eq_zero_of_continuousOn
      (((continuousOn_sqrt_deriv01 α).sub (continuousOn_sqrt_deriv01 β)).pow 2)
      (fun t _ => sq_nonneg _) hint
    have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, α.deriv01 t = β.deriv01 t := fun t ht => by
      have hsq : Real.sqrt (α.deriv01 t) = Real.sqrt (β.deriv01 t) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht))
      rw [← Real.sq_sqrt (α.deriv01_nonneg ht), ← Real.sq_sqrt (β.deriv01_nonneg ht), hsq]
    ext u hu
    rw [← integral_deriv01_eq_apply α hu, ← integral_deriv01_eq_apply β hu]
    apply integral_congr; rw [uIcc_of_le hu.1]
    exact fun t ht => hderiv_eq t ⟨ht.1, le_trans ht.2 hu.2⟩
  · rintro rfl; exact hellingerSim_self α

/-- Gram determinant inequality for $C$:
$(C(\alpha, \gamma) - C(\alpha, \beta) C(\beta, \gamma))^2 \le
(1 - C(\alpha, \beta)^2)(1 - C(\beta, \gamma)^2)$. -/
theorem hellingerSim_sub_mul_sq_le (α β γ : Diff01) :
    (hellingerSim α γ - hellingerSim α β * hellingerSim β γ) ^ 2 ≤
      (1 - hellingerSim α β ^ 2) * (1 - hellingerSim β γ ^ 2) := by
  set c₁ := hellingerSim α β; set c₂ := hellingerSim β γ; set c₃ := hellingerSim α γ
  have h11 : ⟪α.sqrtDerivL2 - c₁ • β.sqrtDerivL2, α.sqrtDerivL2 - c₁ • β.sqrtDerivL2⟫_ℝ =
      1 - c₁ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      Diff01.inner_sqrtDerivL2, hellingerSim_self, hellingerSim_comm β α]
    change 1 - c₁ * c₁ - (c₁ * c₁ - c₁ * (c₁ * 1)) = 1 - c₁ ^ 2; ring
  have h22 : ⟪γ.sqrtDerivL2 - c₂ • β.sqrtDerivL2, γ.sqrtDerivL2 - c₂ • β.sqrtDerivL2⟫_ℝ =
      1 - c₂ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      Diff01.inner_sqrtDerivL2, hellingerSim_self, hellingerSim_comm γ β]
    change 1 - c₂ * c₂ - (c₂ * c₂ - c₂ * (c₂ * 1)) = 1 - c₂ ^ 2; ring
  have h12 : ⟪α.sqrtDerivL2 - c₁ • β.sqrtDerivL2, γ.sqrtDerivL2 - c₂ • β.sqrtDerivL2⟫_ℝ =
      c₃ - c₁ * c₂ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      Diff01.inner_sqrtDerivL2, hellingerSim_self]
    change c₃ - c₁ * c₂ - (c₂ * c₁ - c₂ * (c₁ * 1)) = c₃ - c₁ * c₂; ring
  have hcs := real_inner_mul_inner_self_le
    (α.sqrtDerivL2 - c₁ • β.sqrtDerivL2) (γ.sqrtDerivL2 - c₂ • β.sqrtDerivL2)
  rw [h11, h22, h12, ← sq] at hcs; exact hcs

/-! ### First Hellinger distance $\theta(\alpha, \beta) = \arccos C(\alpha, \beta)$ -/

/-- The first Hellinger distance $\theta(\alpha, \beta) = \arccos C(\alpha, \beta)$. -/
noncomputable def hellingerAngle (α β : Diff01) : ℝ := Real.arccos (hellingerSim α β)

/-- Unfolding lemma for `hellingerAngle`. -/
theorem hellingerAngle_def (α β : Diff01) :
    hellingerAngle α β = Real.arccos (hellingerSim α β) := by rfl

/-- The first Hellinger distance $\theta(\alpha, \beta)$ is the unoriented angle between
$\sqrt{\alpha'}$ and $\sqrt{\beta'}$ on the unit sphere in $L^2([0, 1])$. -/
theorem Diff01.angle_sqrtDerivL2 (α β : Diff01) :
    InnerProductGeometry.angle α.sqrtDerivL2 β.sqrtDerivL2 = hellingerAngle α β := by
  rw [InnerProductGeometry.angle, Diff01.inner_sqrtDerivL2, Diff01.norm_sqrtDerivL2,
      Diff01.norm_sqrtDerivL2, mul_one, div_one, hellingerAngle_def]

/-- The Hellinger angle is non-negative: $0 \le \theta(\alpha, \beta)$. -/
theorem hellingerAngle_nonneg (α β : Diff01) : 0 ≤ hellingerAngle α β := Real.arccos_nonneg _

/-- The Hellinger angle is strictly less than $\pi / 2$: $\theta(\alpha, \beta) < \pi / 2$. -/
theorem hellingerAngle_lt_pi_div_two (α β : Diff01) : hellingerAngle α β < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.mpr (hellingerSim_pos α β)

private theorem hellingerAngle_mem_Icc (α β : Diff01) :
    hellingerAngle α β ∈ Icc 0 (Real.pi / 2) :=
  ⟨hellingerAngle_nonneg α β, le_of_lt (hellingerAngle_lt_pi_div_two α β)⟩

/-- The Hellinger angle of a diffeomorphism with itself is $0$: $\theta(\alpha, \alpha) = 0$. -/
@[simp]
theorem hellingerAngle_self (α : Diff01) :
    hellingerAngle α α = 0 := by rw [hellingerAngle_def, hellingerSim_self, Real.arccos_one]

/-- $\theta(\alpha, \beta) = 0$ if and only if $\alpha = \beta$. -/
theorem hellingerAngle_eq_zero_iff (α β : Diff01) : hellingerAngle α β = 0 ↔ α = β := by
  rw [hellingerAngle_def, Real.arccos_eq_zero, ← hellingerSim_eq_one_iff]
  exact ⟨fun h => le_antisymm (hellingerSim_le_one α β) h, ge_of_eq⟩

/-- The Hellinger angle is symmetric: $\theta(\alpha, \beta) = \theta(\beta, \alpha)$. -/
theorem hellingerAngle_comm (α β : Diff01) :
    hellingerAngle α β = hellingerAngle β α := by simp [hellingerAngle_def, hellingerSim_comm]

/-- Cosine of the Hellinger angle: $\cos \theta(\alpha, \beta) = C(\alpha, \beta)$. -/
@[simp]
theorem cos_hellingerAngle (α β : Diff01) :
    Real.cos (hellingerAngle α β) = hellingerSim α β :=
  Real.cos_arccos (by linarith [hellingerSim_nonneg α β]) (hellingerSim_le_one α β)

/-- Sine of the Hellinger angle: $\sin \theta(\alpha, \beta) = \sqrt{1 - C(\alpha, \beta)^2}$. -/
theorem sin_hellingerAngle (α β : Diff01) :
    Real.sin (hellingerAngle α β) = Real.sqrt (1 - hellingerSim α β ^ 2) :=
  Real.sin_arccos (hellingerSim α β)

/-- The Hellinger angle satisfies the triangle inequality. -/
theorem hellingerAngle_triangle (α β γ : Diff01) :
    hellingerAngle α γ ≤ hellingerAngle α β + hellingerAngle β γ := by
  set θ₁ := hellingerAngle α β; set θ₂ := hellingerAngle β γ; set θ₃ := hellingerAngle α γ
  set c₁ := hellingerSim α β; set c₂ := hellingerSim β γ; set c₃ := hellingerSim α γ
  have hθ₁₂ : θ₁ + θ₂ ∈ Icc 0 Real.pi :=
    ⟨add_nonneg (hellingerAngle_nonneg α β) (hellingerAngle_nonneg β γ),
      by linarith [hellingerAngle_lt_pi_div_two α β, hellingerAngle_lt_pi_div_two β γ]⟩
  have hθ₃ : θ₃ ∈ Icc 0 Real.pi :=
    ⟨hellingerAngle_nonneg α γ, by linarith [hellingerAngle_lt_pi_div_two α γ, Real.pi_pos]⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge hθ₁₂ hθ₃, Real.cos_add,
      cos_hellingerAngle, cos_hellingerAngle, cos_hellingerAngle,
      sin_hellingerAngle, sin_hellingerAngle]
  have hsqrt := Real.sqrt_le_sqrt (hellingerSim_sub_mul_sq_le α β γ)
  rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (by nlinarith [hellingerSim_nonneg α β, hellingerSim_le_one α β])] at hsqrt
  linarith [neg_le_abs (c₃ - c₁ * c₂)]

/-- The metric space structure on $\mathrm{Diff}([0, 1])$ induced by `hellingerAngle`. -/
@[instance_reducible]
noncomputable def hellingerAngleMetricSpace : MetricSpace Diff01 where
  dist := hellingerAngle
  dist_self := hellingerAngle_self
  dist_comm := hellingerAngle_comm
  dist_triangle := hellingerAngle_triangle
  edist α β := ENNReal.ofReal (hellingerAngle α β)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := (hellingerAngle_eq_zero_iff _ _).mp

/-- The distance induced by `hellingerAngleMetricSpace` is `hellingerAngle`. -/
theorem hellingerAngleMetricSpace_dist (α β : Diff01) :
    @dist Diff01 hellingerAngleMetricSpace.toDist α β = hellingerAngle α β := by rfl

/-! ### Metric preservation under monotone subadditive functions (Lemma 1) -/

/-- Repaired Lemma 1, re-exported from
`PaperLib/Topology/MetricSpace/MetricPreserving.lean` (`_root_.MetricSpace.ofSubadditive`). -/
@[instance_reducible]
noncomputable def metricSpaceOfSubadditive {X : Type*} [MetricSpace X]
    (S : Set ℝ) (F : ℝ → ℝ)
    (hS : ∀ x y : X, dist x y ∈ S)
    (hF_zero : ∀ a ∈ S, F a = 0 ↔ a = 0)
    (hF_mono : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, c ≤ a + b → F c ≤ F (a + b))
    (hF_subadd : ∀ a ∈ S, ∀ b ∈ S, F (a + b) ≤ F a + F b) : MetricSpace X :=
  _root_.MetricSpace.ofSubadditive S F hS hF_zero hF_mono hF_subadd

/-- Specialization of `metricSpaceOfSubadditive` to monotone subadditive functions on
$[0, \infty)$, re-exported from `_root_.MetricSpace.ofSubadditiveMonotone`. -/
@[instance_reducible]
noncomputable def metricSpaceOfSubadditiveMonotone {X : Type*} [MetricSpace X]
    (F : ℝ → ℝ) (hF_zero : ∀ a ≥ (0 : ℝ), F a = 0 ↔ a = 0)
    (hF_mono : MonotoneOn F (Ici 0))
    (hF_subadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), F (a + b) ≤ F a + F b) : MetricSpace X :=
  _root_.MetricSpace.ofSubadditiveMonotone F hF_zero hF_mono hF_subadd

/-- The continuous piecewise-linear counterexample `Metric.nonmonotoneCounterexampleF`. -/
noncomputable def subadditiveCounterexampleF (x : ℝ) : ℝ := Metric.nonmonotoneCounterexampleF x

/-- Unfolding lemma for `subadditiveCounterexampleF`. -/
theorem subadditiveCounterexampleF_def (x : ℝ) :
    subadditiveCounterexampleF x = Metric.nonmonotoneCounterexampleF x := by rfl

/-- Necessity of monotonicity in Lemma 1: `subadditiveCounterexampleF` is non-negative, vanishes
on $[0, \infty)$ only at $0$, and is subadditive on $[0, \infty)$, yet $F(\mathrm{dist}(x, y))$
fails the triangle inequality on $\mathbb{R}$. -/
theorem not_triangle_of_subadditive_without_monotone :
    (∀ a ≥ (0 : ℝ), 0 ≤ subadditiveCounterexampleF a) ∧
    (∀ a ≥ (0 : ℝ), subadditiveCounterexampleF a = 0 ↔ a = 0) ∧
    (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), subadditiveCounterexampleF (a + b) ≤
      subadditiveCounterexampleF a + subadditiveCounterexampleF b) ∧
    ¬ (∀ x y z : ℝ, subadditiveCounterexampleF (dist x z) ≤
      subadditiveCounterexampleF (dist x y) + subadditiveCounterexampleF (dist y z)) := by
  simp only [subadditiveCounterexampleF_def]
  exact Metric.not_triangle_of_nonmonotone_subadditive

/-! ### Second and third Hellinger distances $S(\alpha, \beta)$ and $H(\alpha, \beta)$ -/

/-- The second Hellinger distance $S(\alpha, \beta) = \sqrt{1 - C(\alpha, \beta)^2}$. -/
noncomputable def hellingerSin (α β : Diff01) : ℝ := Real.sqrt (1 - hellingerSim α β ^ 2)

/-- Unfolding lemma for `hellingerSin`. -/
theorem hellingerSin_def (α β : Diff01) :
    hellingerSin α β = Real.sqrt (1 - hellingerSim α β ^ 2) := by rfl

/-- The second Hellinger distance equals $\sin \theta(\alpha, \beta)$. -/
theorem hellingerSin_eq_sin_hellingerAngle (α β : Diff01) :
    hellingerSin α β = Real.sin (hellingerAngle α β) := (sin_hellingerAngle α β).symm

/-- The second Hellinger distance is non-negative: $0 \le S(\alpha, \beta)$. -/
theorem hellingerSin_nonneg (α β : Diff01) : 0 ≤ hellingerSin α β := Real.sqrt_nonneg _

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$, $S(\alpha, \alpha) = 0$. -/
@[simp]
theorem hellingerSin_self (α : Diff01) :
    hellingerSin α α = 0 := by simp [hellingerSin_eq_sin_hellingerAngle]

/-- $S(\alpha, \beta) = 0$ if and only if $\alpha = \beta$. -/
theorem hellingerSin_eq_zero_iff (α β : Diff01) : hellingerSin α β = 0 ↔ α = β := by
  rw [hellingerSin_def,
      Real.sqrt_eq_zero (by nlinarith [hellingerSim_nonneg α β, hellingerSim_le_one α β]),
      sub_eq_zero, eq_comm]
  have h1 : hellingerSim α β ^ 2 = 1 ↔ hellingerSim α β = 1 :=
    ⟨fun h => by nlinarith [hellingerSim_nonneg α β], fun h => by rw [h, one_pow]⟩
  rw [h1, hellingerSim_eq_one_iff]

/-- The second Hellinger distance is symmetric: $S(\alpha, \beta) = S(\beta, \alpha)$. -/
theorem hellingerSin_comm (α β : Diff01) :
    hellingerSin α β = hellingerSin β α := by simp only [hellingerSin_def, hellingerSim_comm]

/-- The second Hellinger distance satisfies the triangle inequality. -/
theorem hellingerSin_triangle (α β γ : Diff01) :
    hellingerSin α γ ≤ hellingerSin α β + hellingerSin β γ := by
  simp only [hellingerSin_eq_sin_hellingerAngle]
  exact Real.sin_le_sin_add_sin_of_le_add (hellingerAngle_mem_Icc α β)
    (hellingerAngle_mem_Icc β γ) (hellingerAngle_mem_Icc α γ) (hellingerAngle_triangle α β γ)

/-- The metric space structure on $\mathrm{Diff}([0, 1])$ induced by `hellingerSin`. -/
@[instance_reducible]
noncomputable def hellingerSinMetricSpace : MetricSpace Diff01 where
  dist := hellingerSin
  dist_self := hellingerSin_self
  dist_comm := hellingerSin_comm
  dist_triangle := hellingerSin_triangle
  edist α β := ENNReal.ofReal (hellingerSin α β)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := (hellingerSin_eq_zero_iff _ _).mp

/-- The distance induced by `hellingerSinMetricSpace` is `hellingerSin`. -/
theorem hellingerSinMetricSpace_dist (α β : Diff01) :
    @dist Diff01 hellingerSinMetricSpace.toDist α β = hellingerSin α β := by rfl

private theorem sin_eq_zero_iff_of_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) :
    Real.sin a = 0 ↔ a = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ha' : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  simpa [Real.sin_zero] using Real.strictMonoOn_sin.injOn.eq_iff ha' h0

private theorem sin_mono_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) (hab : a ≤ b) :
    Real.sin a ≤ Real.sin b :=
  (Real.strictMonoOn_sin.monotoneOn.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos])))
    ha hb hab

/-- Metric space structure for $\sin(\min(\theta, \pi / 2))$ via Lemma 1. -/
@[instance_reducible]
noncomputable def hellingerSinMetricSpace_of_lemma1 : MetricSpace Diff01 :=
  @metricSpaceOfSubadditive Diff01 hellingerAngleMetricSpace
    (Icc 0 (Real.pi / 2)) (fun x => Real.sin (min x (Real.pi / 2)))
    hellingerAngle_mem_Icc
    (fun a ha => by rw [min_eq_left ha.2]; exact sin_eq_zero_iff_of_mem_Icc ha)
    (fun a ha b hb c hc hcab => by
      have hm : min (a + b) (Real.pi / 2) ∈ Icc 0 (Real.pi / 2) :=
        ⟨le_min (add_nonneg ha.1 hb.1) (by linarith [Real.pi_pos]), min_le_right _ _⟩
      rw [min_eq_left hc.2]; exact sin_mono_of_mem_Icc hc hm (le_min hcab hc.2))
    (fun a ha b hb => by
      rw [min_eq_left ha.2, min_eq_left hb.2]
      have hm : min (a + b) (Real.pi / 2) ∈ Icc 0 (Real.pi / 2) :=
        ⟨le_min (add_nonneg ha.1 hb.1) (by linarith [Real.pi_pos]), min_le_right _ _⟩
      exact Real.sin_le_sin_add_sin_of_le_add ha hb hm (min_le_left _ _))

/-- The half-angle Hellinger distance $\frac{1}{2}\theta(\alpha, \beta)$. -/
noncomputable def hellingerHalfAngle (α β : Diff01) : ℝ := hellingerAngle α β / 2

/-- Unfolding lemma for `hellingerHalfAngle`. -/
theorem hellingerHalfAngle_def (α β : Diff01) :
    hellingerHalfAngle α β = hellingerAngle α β / 2 := by rfl

/-- The half-angle Hellinger distance is non-negative. -/
theorem hellingerHalfAngle_nonneg (α β : Diff01) : 0 ≤ hellingerHalfAngle α β :=
  div_nonneg (hellingerAngle_nonneg α β) zero_le_two

/-- The half-angle Hellinger distance of a diffeomorphism with itself is $0$. -/
@[simp]
theorem hellingerHalfAngle_self (α : Diff01) :
    hellingerHalfAngle α α = 0 := by simp [hellingerHalfAngle_def]

/-- The half-angle Hellinger distance vanishes if and only if $\alpha = \beta$. -/
theorem hellingerHalfAngle_eq_zero_iff (α β : Diff01) :
    hellingerHalfAngle α β = 0 ↔ α = β := by
  rw [hellingerHalfAngle_def, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
      hellingerAngle_eq_zero_iff]

/-- The half-angle Hellinger distance is symmetric. -/
theorem hellingerHalfAngle_comm (α β : Diff01) :
    hellingerHalfAngle α β = hellingerHalfAngle β α := by
  rw [hellingerHalfAngle_def, hellingerAngle_comm, ← hellingerHalfAngle_def]

/-- The half-angle Hellinger distance satisfies the triangle inequality. -/
theorem hellingerHalfAngle_triangle (α β γ : Diff01) :
    hellingerHalfAngle α γ ≤ hellingerHalfAngle α β + hellingerHalfAngle β γ := by
  simp only [hellingerHalfAngle_def]; linarith [hellingerAngle_triangle α β γ]

/-- Metric space structure for $\frac{1}{2}\theta(\alpha, \beta)$ via Lemma 1. -/
@[instance_reducible]
noncomputable def hellingerHalfAngleMetricSpace : MetricSpace Diff01 :=
  @metricSpaceOfSubadditive Diff01 hellingerAngleMetricSpace
    (Icc 0 (Real.pi / 2)) (fun x => x / 2)
    hellingerAngle_mem_Icc (fun _ _ => by simp)
    (fun _ _ _ _ _ _ _ => by linarith) (fun _ _ _ _ => by linarith)

/-- The sine half-angle Hellinger distance $\sin\frac{\theta(\alpha, \beta)}{2}$. -/
noncomputable def hellingerSinHalfAngle (α β : Diff01) : ℝ :=
  Real.sin (hellingerAngle α β / 2)

/-- Unfolding lemma for `hellingerSinHalfAngle`. -/
theorem hellingerSinHalfAngle_def (α β : Diff01) :
    hellingerSinHalfAngle α β = Real.sin (hellingerAngle α β / 2) := by rfl

/-- The sine half-angle Hellinger distance is non-negative. -/
theorem hellingerSinHalfAngle_nonneg (α β : Diff01) : 0 ≤ hellingerSinHalfAngle α β := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (hellingerAngle_nonneg α β) zero_le_two)
  linarith [hellingerAngle_lt_pi_div_two α β, Real.pi_pos]

/-- The sine half-angle Hellinger distance of a diffeomorphism with itself is $0$. -/
@[simp]
theorem hellingerSinHalfAngle_self (α : Diff01) :
    hellingerSinHalfAngle α α = 0 := by simp [hellingerSinHalfAngle_def]

private theorem half_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) :
    a / 2 ∈ Icc 0 (Real.pi / 2) :=
  ⟨by linarith [ha.1], by linarith [ha.2, Real.pi_pos]⟩

private theorem half_add_mem_Icc {a b : ℝ}
    (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) :
    (a + b) / 2 ∈ Icc 0 (Real.pi / 2) :=
  ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- The sine half-angle Hellinger distance vanishes if and only if $\alpha = \beta$. -/
theorem hellingerSinHalfAngle_eq_zero_iff (α β : Diff01) :
    hellingerSinHalfAngle α β = 0 ↔ α = β := by
  rw [hellingerSinHalfAngle_def,
      sin_eq_zero_iff_of_mem_Icc (half_mem_Icc (hellingerAngle_mem_Icc α β)),
      div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0), hellingerAngle_eq_zero_iff]

/-- The sine half-angle Hellinger distance is symmetric. -/
theorem hellingerSinHalfAngle_comm (α β : Diff01) :
    hellingerSinHalfAngle α β = hellingerSinHalfAngle β α := by
  rw [hellingerSinHalfAngle_def, hellingerAngle_comm, ← hellingerSinHalfAngle_def]

/-- The sine half-angle Hellinger distance satisfies the triangle inequality. -/
theorem hellingerSinHalfAngle_triangle (α β γ : Diff01) :
    hellingerSinHalfAngle α γ ≤ hellingerSinHalfAngle α β + hellingerSinHalfAngle β γ := by
  simp only [hellingerSinHalfAngle_def]
  exact Real.sin_le_sin_add_sin_of_le_add
    (half_mem_Icc (hellingerAngle_mem_Icc α β)) (half_mem_Icc (hellingerAngle_mem_Icc β γ))
    (half_mem_Icc (hellingerAngle_mem_Icc α γ)) (by linarith [hellingerAngle_triangle α β γ])

/-- Metric space structure for $\sin(\theta / 2)$ via Lemma 1 (`metricSpaceOfSubadditive`). -/
@[instance_reducible]
noncomputable def hellingerSinHalfAngleMetricSpace : MetricSpace Diff01 :=
  @metricSpaceOfSubadditive Diff01 hellingerAngleMetricSpace
    (Icc 0 (Real.pi / 2)) (fun x => Real.sin (x / 2))
    hellingerAngle_mem_Icc
    (fun a ha => by
      rw [sin_eq_zero_iff_of_mem_Icc (half_mem_Icc ha), div_eq_zero_iff,
        or_iff_left (by norm_num : (2 : ℝ) ≠ 0)])
    (fun _ ha _ hb _ hc _ =>
      sin_mono_of_mem_Icc (half_mem_Icc hc) (half_add_mem_Icc ha hb) (by linarith))
    (fun a ha b hb => Real.sin_le_sin_add_sin_of_le_add (half_mem_Icc ha) (half_mem_Icc hb)
      (half_add_mem_Icc ha hb) (by rw [add_div]))

/-- The third Hellinger distance $H(\alpha, \beta) = \sqrt{1 - C(\alpha, \beta)}$. -/
noncomputable def hellingerDist (α β : Diff01) : ℝ := Real.sqrt (1 - hellingerSim α β)

/-- Unfolding lemma for `hellingerDist`. -/
theorem hellingerDist_def (α β : Diff01) :
    hellingerDist α β = Real.sqrt (1 - hellingerSim α β) := by rfl

/-- Trigonometric identity $H(\alpha, \beta) = \sqrt{2} \sin\frac{\theta(\alpha, \beta)}{2}$. -/
theorem hellingerDist_eq_sqrt_two_mul_sin_half (α β : Diff01) :
    hellingerDist α β = Real.sqrt 2 * Real.sin (hellingerAngle α β / 2) := by
  rw [hellingerDist_def, ← cos_hellingerAngle]
  set θ := hellingerAngle α β
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (θ / 2); linarith
  have hsub : 1 - Real.cos θ = (Real.sqrt 2 * Real.sin (θ / 2)) ^ 2 := by
    rw [hcos, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (hellingerAngle_nonneg α β) zero_le_two)
      (by linarith [hellingerAngle_lt_pi_div_two α β, Real.pi_pos])
  rw [hsub, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hsin_nn)]

/-- The third Hellinger distance is non-negative: $0 \le H(\alpha, \beta)$. -/
theorem hellingerDist_nonneg (α β : Diff01) : 0 ≤ hellingerDist α β := Real.sqrt_nonneg _

/-- For any $\alpha \in \mathrm{Diff}([0, 1])$, $H(\alpha, \alpha) = 0$. -/
@[simp]
theorem hellingerDist_self (α : Diff01) :
    hellingerDist α α = 0 := by simp [hellingerDist_def]

/-- $H(\alpha, \beta) = 0$ if and only if $\alpha = \beta$. -/
theorem hellingerDist_eq_zero_iff (α β : Diff01) : hellingerDist α β = 0 ↔ α = β := by
  rw [hellingerDist_eq_sqrt_two_mul_sin_half, mul_eq_zero,
      or_iff_right (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)), ← hellingerSinHalfAngle_def,
      hellingerSinHalfAngle_eq_zero_iff]

/-- The third Hellinger distance is symmetric: $H(\alpha, \beta) = H(\beta, \alpha)$. -/
theorem hellingerDist_comm (α β : Diff01) :
    hellingerDist α β = hellingerDist β α := by simp only [hellingerDist_def, hellingerSim_comm]

/-- The third Hellinger distance satisfies the triangle inequality. -/
theorem hellingerDist_triangle (α β γ : Diff01) :
    hellingerDist α γ ≤ hellingerDist α β + hellingerDist β γ := by
  simp only [hellingerDist_eq_sqrt_two_mul_sin_half, ← hellingerSinHalfAngle_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hellingerSinHalfAngle_triangle α β γ) (Real.sqrt_nonneg 2)

/-- The metric space structure on $\mathrm{Diff}([0, 1])$ induced by `hellingerDist`. -/
@[instance_reducible]
noncomputable def hellingerDistMetricSpace : MetricSpace Diff01 where
  dist := hellingerDist
  dist_self := hellingerDist_self
  dist_comm := hellingerDist_comm
  dist_triangle := hellingerDist_triangle
  edist α β := ENNReal.ofReal (hellingerDist α β)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := (hellingerDist_eq_zero_iff _ _).mp

/-- The distance induced by `hellingerDistMetricSpace` is `hellingerDist`. -/
theorem hellingerDistMetricSpace_dist (α β : Diff01) :
    @dist Diff01 hellingerDistMetricSpace.toDist α β = hellingerDist α β := by rfl

/-- Metric space structure for $H = \sqrt{2}\sin(\theta / 2)$ via Lemma 1. -/
@[instance_reducible]
noncomputable def hellingerDistMetricSpace_of_lemma1 : MetricSpace Diff01 :=
  @metricSpaceOfSubadditive Diff01 hellingerAngleMetricSpace
    (Icc 0 (Real.pi / 2)) (fun x => Real.sqrt 2 * Real.sin (x / 2))
    hellingerAngle_mem_Icc
    (fun a ha => by
      rw [mul_eq_zero, or_iff_right (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)),
        sin_eq_zero_iff_of_mem_Icc (half_mem_Icc ha), div_eq_zero_iff,
        or_iff_left (by norm_num : (2 : ℝ) ≠ 0)])
    (fun _ ha _ hb _ hc _ => mul_le_mul_of_nonneg_left
      (sin_mono_of_mem_Icc (half_mem_Icc hc) (half_add_mem_Icc ha hb) (by linarith))
      (Real.sqrt_nonneg 2))
    (fun a ha b hb => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_add_sin_of_le_add (half_mem_Icc ha) (half_mem_Icc hb)
          (half_add_mem_Icc ha hb) (by rw [add_div]))
        (Real.sqrt_nonneg 2))

/-! ### Right-invariance under reparametrizations -/

/-- Right-invariance of $C(\alpha, \beta)$ under reparametrizations:
$C(\alpha \circ \gamma, \beta \circ \gamma) = C(\alpha, \beta)$. -/
theorem hellingerSim_comp_right (α β γ : Diff01) :
    hellingerSim (α * γ) (β * γ) = hellingerSim α β := by
  rw [hellingerSim_def, hellingerSim_def]
  set g : ℝ → ℝ := fun s => Real.sqrt (α.deriv01 s) * Real.sqrt (β.deriv01 s)
  have hcongr : EqOn (fun t => Real.sqrt ((α * γ).deriv01 t) * Real.sqrt ((β * γ).deriv01 t))
      (fun t => (g ∘ γ) t * γ.deriv01 t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    have hγt : γ t ∈ Icc (0 : ℝ) 1 := γ.mapsTo_Icc ht
    dsimp [g, Function.comp_def]
    rw [Diff01.deriv01_mul α γ ht, Diff01.deriv01_mul β γ ht,
        Real.sqrt_mul (α.deriv01_nonneg hγt), Real.sqrt_mul (β.deriv01_nonneg hγt),
        mul_mul_mul_comm, Real.mul_self_sqrt (γ.deriv01_nonneg ht)]
  rw [integral_congr hcongr]
  have hsub := integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1) (g := g)
    γ.continuous.continuousOn
    (fun t ht => hasDerivAt_of_mem_Ioo γ (by simpa using ht))
    (fun t ht => γ.deriv01_nonneg (Ioo_subset_Icc_self (by simpa using ht)))
  rw [hsub, γ.map_zero, γ.map_one]

/-- Right-invariance of $\theta(\alpha, \beta)$ on $\mathrm{Diff}([0, 1])$. -/
theorem hellingerAngle_comp_right (α β γ : Diff01) :
    hellingerAngle (α * γ) (β * γ) = hellingerAngle α β := by
  rw [hellingerAngle_def, hellingerSim_comp_right, ← hellingerAngle_def]

/-- Right-invariance of $S(\alpha, \beta)$ on $\mathrm{Diff}([0, 1])$. -/
theorem hellingerSin_comp_right (α β γ : Diff01) :
    hellingerSin (α * γ) (β * γ) = hellingerSin α β := by
  rw [hellingerSin_def, hellingerSim_comp_right, ← hellingerSin_def]

/-- Right-invariance of $H(\alpha, \beta)$ on $\mathrm{Diff}([0, 1])$. -/
theorem hellingerDist_comp_right (α β γ : Diff01) :
    hellingerDist (α * γ) (β * γ) = hellingerDist α β := by
  rw [hellingerDist_def, hellingerSim_comp_right, ← hellingerDist_def]

/-- Reduction of $C(\alpha, \beta)$ to comparison with the identity:
$C(\alpha, \beta) = C(\alpha \circ \beta^{-1}, \mathrm{id})$. -/
theorem hellingerSim_eq_mul_inv_one (α β : Diff01) :
    hellingerSim α β = hellingerSim (α * β⁻¹) 1 := by
  rw [← hellingerSim_comp_right (α * β⁻¹) 1 β, inv_mul_cancel_right, one_mul]

/-- Symmetry of $C(\alpha, \mathrm{id})$ under inversion:
$C(\alpha, \mathrm{id}) = C(\alpha^{-1}, \mathrm{id})$. -/
theorem hellingerSim_one_eq_inv_one (α : Diff01) :
    hellingerSim α 1 = hellingerSim α⁻¹ 1 := by
  rw [← hellingerSim_comp_right α 1 α⁻¹, mul_inv_cancel, one_mul, hellingerSim_comm]

/-- Reduction $\theta(\alpha, \beta) = \theta(\alpha \circ \beta^{-1}, \mathrm{id})$. -/
theorem hellingerAngle_eq_mul_inv_one (α β : Diff01) :
    hellingerAngle α β = hellingerAngle (α * β⁻¹) 1 := by
  rw [hellingerAngle_def, hellingerSim_eq_mul_inv_one, ← hellingerAngle_def]

/-- Symmetry $\theta(\alpha, \mathrm{id}) = \theta(\alpha^{-1}, \mathrm{id})$. -/
theorem hellingerAngle_one_eq_inv_one (α : Diff01) :
    hellingerAngle α 1 = hellingerAngle α⁻¹ 1 := by
  rw [hellingerAngle_def, hellingerSim_one_eq_inv_one, ← hellingerAngle_def]

/-- Reduction $S(\alpha, \beta) = S(\alpha \circ \beta^{-1}, \mathrm{id})$. -/
theorem hellingerSin_eq_mul_inv_one (α β : Diff01) :
    hellingerSin α β = hellingerSin (α * β⁻¹) 1 := by
  rw [hellingerSin_def, hellingerSim_eq_mul_inv_one, ← hellingerSin_def]

/-- Symmetry $S(\alpha, \mathrm{id}) = S(\alpha^{-1}, \mathrm{id})$. -/
theorem hellingerSin_one_eq_inv_one (α : Diff01) :
    hellingerSin α 1 = hellingerSin α⁻¹ 1 := by
  rw [hellingerSin_def, hellingerSim_one_eq_inv_one, ← hellingerSin_def]

/-- Reduction $H(\alpha, \beta) = H(\alpha \circ \beta^{-1}, \mathrm{id})$. -/
theorem hellingerDist_eq_mul_inv_one (α β : Diff01) :
    hellingerDist α β = hellingerDist (α * β⁻¹) 1 := by
  rw [hellingerDist_def, hellingerSim_eq_mul_inv_one, ← hellingerDist_def]

/-- Symmetry $H(\alpha, \mathrm{id}) = H(\alpha^{-1}, \mathrm{id})$. -/
theorem hellingerDist_one_eq_inv_one (α : Diff01) :
    hellingerDist α 1 = hellingerDist α⁻¹ 1 := by
  rw [hellingerDist_def, hellingerSim_one_eq_inv_one, ← hellingerDist_def]

end Papers.arxiv_2603_08807
