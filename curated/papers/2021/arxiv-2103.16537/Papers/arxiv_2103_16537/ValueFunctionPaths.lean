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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Admissible Path Calculus and Time-Independence of the Value Function

Foundational trajectory operations for the 2D shape-registration variational problem under
standard Lean axioms: straight-line admissibility, coordinate monotonicity, Cauchy–Schwarz action
estimates, affine rescaling, and time-independence of the dynamic programming value function.

## Main declarations

* `Papers.arxiv_2103_16537.straightLinePath`, `isAdmissiblePathTo_straightLinePath`,
  `admissiblePathTo_nonempty`: straight-line trajectory and non-emptiness of $\mathcal{A}(t, x)$.
* `Papers.arxiv_2103_16537.pathActionOn_le_mul_sqrt`, `valueFunction_le_mul_sqrt`,
  `bddAbove_pathActionOn_admissiblePathTo`: Cauchy–Schwarz upper bounds on action integrals.
* `Papers.arxiv_2103_16537.timeValueFunction_eq_valueFunction`: reparametrisation invariance
  $u(t, x) = u(1, x)$ for $t \in (0, 1]$ and $x \in [0, 1]^2$.

## Source correspondence

* `chapters/problem.tex`: `\label{eq:prob}` (lines 5–12).
* `chapters/value.tex`: `\label{eq:value}` and time-independence discussion (lines 6–18).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Coordinate Projections, Domain Compactness, and Straight-Line Paths -/

private lemma lipschitzWith_coord (i : Fin 2) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- Compactness of the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
theorem isCompact_box01 : IsCompact box01 := by
  have hclosed : IsClosed box01 := by
    rw [box01_def, unitInterval01_def]
    exact (isClosed_Icc.preimage (lipschitzWith_coord 0).continuous).inter
      (isClosed_Icc.preimage (lipschitzWith_coord 1).continuous)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    hclosed fun x hx ↦ ?_
  rw [mem_box01_iff] at hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_of_nonneg hx.1.1]
    nlinarith [hx.1.1, hx.1.2]
  have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_of_nonneg hx.2.1]
    nlinarith [hx.2.1, hx.2.2]
  calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by positivity)

/-- Coordinate projection of an absolutely continuous curve in $\mathbb{R}^2$ is absolutely
continuous. -/
theorem ac_coord_of_ac {a b : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : AbsolutelyContinuousOnInterval φ a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun τ ↦ φ τ i) a b :=
  (lipschitzWith_coord i).comp_absolutelyContinuousOnInterval hφ

/-- A curve in $\mathbb{R}^2$ with absolutely continuous coordinates is absolutely continuous. -/
theorem ac_of_ac_coords {a b : ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : AbsolutelyContinuousOnInterval (fun τ ↦ φ τ 0) a b)
    (h1 : AbsolutelyContinuousOnInterval (fun τ ↦ φ τ 1) a b) :
    AbsolutelyContinuousOnInterval φ a b := by
  have he0 : LipschitzWith 1 (fun r : ℝ ↦ r • vec2 1 0) := by
    have hnorm : ‖vec2 1 0‖ = 1 := by
      simp [vec2_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [lipschitzWith_iff_dist_le_mul]
    intro r s
    simp [dist_eq_norm, ← sub_smul, norm_smul, hnorm]
  have he1 : LipschitzWith 1 (fun r : ℝ ↦ r • vec2 0 1) := by
    have hnorm : ‖vec2 0 1‖ = 1 := by
      simp [vec2_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [lipschitzWith_iff_dist_le_mul]
    intro r s
    simp [dist_eq_norm, ← sub_smul, norm_smul, hnorm]
  have hac := (he0.comp_absolutelyContinuousOnInterval h0).add
    (he1.comp_absolutelyContinuousOnInterval h1)
  refine hac.congr (fun τ _ ↦ ?_)
  ext i
  fin_cases i <;> simp [Pi.add_apply]

/-- Coordinatewise monotonicity on $[0, 1]$ implies non-negative derivatives almost everywhere on
$[0, 1]$. -/
theorem ae_deriv_nonneg_of_monotoneOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h0 : MonotoneOn (fun τ ↦ γ τ 0) unitInterval01)
    (h1 : MonotoneOn (fun τ ↦ γ τ 1) unitInterval01) :
    ∀ᵐ s ∂volume.restrict unitInterval01,
      0 ≤ deriv (fun τ ↦ γ τ 0) s ∧ 0 ≤ deriv (fun τ ↦ γ τ 1) s := by
  have hne_01 : ∀ᵐ s ∂volume.restrict unitInterval01, s ∈ Set.Ioo 0 1 := by
    rw [unitInterval01_def, ae_restrict_iff' measurableSet_Icc]
    have hs0 : ∀ᵐ s : ℝ, s ≠ 0 := ae_iff.mpr (by simp)
    have hs1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hs0, hs1] with s h_ne0 h_ne1 hs
    exact ⟨lt_of_le_of_ne hs.1 h_ne0.symm, lt_of_le_of_ne hs.2 h_ne1⟩
  filter_upwards [hne_01] with s hs
  have hnhds : unitInterval01 ∈ 𝓝 s := by
    rw [unitInterval01_def]
    exact Icc_mem_nhds hs.1 hs.2
  rw [← derivWithin_of_mem_nhds hnhds, ← derivWithin_of_mem_nhds hnhds]
  exact ⟨h0.derivWithin_nonneg, h1.derivWithin_nonneg⟩

/-- Piecewise-linear trajectory $s \mapsto \min(s / t, 1) x$ reaching $x$ at time $t$. -/
def straightLinePath (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (min (s / t) 1) • x

/-- Definitional unfolding of `straightLinePath`. -/
theorem straightLinePath_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    straightLinePath t x s = (min (s / t) 1) • x := by rfl

/-- For $t \in (0, 1]$ and $x \in [0, 1]^2$, the straight-line trajectory belongs to
$\mathcal{A}(t, x)$. -/
theorem isAdmissiblePathTo_straightLinePath {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) :
    IsAdmissiblePathTo t x (straightLinePath t x) := by
  rw [isAdmissiblePathTo_iff]
  have ht0 : 0 < t := ht.1
  have hlip_coef : LipschitzWith ‖t⁻¹‖₊ (fun s : ℝ ↦ min (s / t) 1) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    calc dist (min (a / t) 1) (min (b / t) 1)
        ≤ dist (a / t) (b / t) := by
          rw [Real.dist_eq, Real.dist_eq]
          simpa using abs_min_sub_min_le_max (a / t) 1 (b / t) 1
      _ = ‖t⁻¹‖ * dist a b := by
          simp [dist_eq_norm, div_eq_mul_inv, ← sub_mul, mul_comm]
  have hlip_coord : ∀ i : Fin 2,
      LipschitzWith (‖x i‖₊ * ‖t⁻¹‖₊) (fun τ ↦ straightLinePath t x τ i) := by
    intro i
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h := lipschitzWith_iff_dist_le_mul.mp hlip_coef a b
    calc dist (straightLinePath t x a i) (straightLinePath t x b i)
        = ‖x i‖ * dist (min (a / t) 1) (min (b / t) 1) := by
          simp [straightLinePath, dist_eq_norm, ← sub_mul, mul_comm]
      _ ≤ ‖x i‖ * (‖t⁻¹‖ * dist a b) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ↑(‖x i‖₊ * ‖t⁻¹‖₊) * dist a b := by simp [mul_assoc]
  refine ⟨ac_of_ac_coords
    (hlip_coord 0).lipschitzOnWith.absolutelyContinuousOnInterval
    (hlip_coord 1).lipschitzOnWith.absolutelyContinuousOnInterval, ?_, ?_, ?_⟩
  · simp [straightLinePath]
  · simp [straightLinePath, div_self ht0.ne']
  · rw [mem_box01_iff] at hx
    have hmono0 : Monotone (fun τ : ℝ ↦ straightLinePath t x τ 0) := by
      intro a b hab
      exact mul_le_mul_of_nonneg_right
        (min_le_min_right 1 (div_le_div_of_nonneg_right hab ht0.le)) hx.1.1
    have hmono1 : Monotone (fun τ : ℝ ↦ straightLinePath t x τ 1) := by
      intro a b hab
      exact mul_le_mul_of_nonneg_right
        (min_le_min_right 1 (div_le_div_of_nonneg_right hab ht0.le)) hx.2.1
    exact Filter.Eventually.of_forall fun s ↦ ⟨hmono0.deriv_nonneg, hmono1.deriv_nonneg⟩

/-- The admissible trajectory set $\mathcal{A}(t, x)$ is non-empty for $t \in (0, 1]$ and
$x \in [0, 1]^2$. -/
theorem admissiblePathTo_nonempty {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) :
    {φ | IsAdmissiblePathTo t x φ}.Nonempty :=
  ⟨straightLinePath t x, isAdmissiblePathTo_straightLinePath ht hx⟩

/-! ### Section 2: Coordinate Monotonicity and Cauchy–Schwarz Action Bounds -/

/-- Each coordinate of an admissible trajectory is monotone non-decreasing on $[0, 1]$. -/
theorem IsAdmissiblePathTo.monotoneOn_coord {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ) (i : Fin 2) :
    MonotoneOn (fun τ ↦ φ τ i) unitInterval01 := by
  rw [isAdmissiblePathTo_iff] at hφ
  rcases hφ with ⟨hac, _, _, hderiv⟩
  intro a ha b hb hab
  rw [mem_unitInterval01_iff] at ha hb
  have haci : AbsolutelyContinuousOnInterval (fun τ ↦ φ τ i) a b :=
    (ac_coord_of_ac hac i).mono (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha.1 hb.2)
  have hsub := haci.integral_deriv_eq_sub
  have hnonneg : 0 ≤ ∫ s in a..b, deriv (fun τ ↦ φ τ i) s := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_nonneg_of_ae
    have hsub_meas : Ioc a b ⊆ unitInterval01 := by
      rw [unitInterval01_def]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)
    filter_upwards [ae_mono (Measure.restrict_mono hsub_meas le_rfl) hderiv] with s hs
    fin_cases i
    · exact hs.1
    · exact hs.2
  linarith

/-- Admissible trajectories are coordinatewise non-decreasing on $[0, 1]$. -/
theorem IsAdmissiblePathTo.coordLe {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ unitInterval01) (hs₂ : s₂ ∈ unitInterval01) (h12 : s₁ ≤ s₂) :
    CoordLe (φ s₁) (φ s₂) := by
  rw [coordLe_iff]
  exact ⟨hφ.monotoneOn_coord 0 hs₁ hs₂ h12, hφ.monotoneOn_coord 1 hs₁ hs₂ h12⟩

/-- Along $[0, t]$, an admissible trajectory in $\mathcal{A}(t, x)$ stays inside $[0, 1]^2$ below
$x$. -/
theorem IsAdmissiblePathTo.mem_box01_of_mem_Icc {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    φ s ∈ box01 ∧ CoordLe (φ s) x := by
  have hs01 : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht.2⟩
  have ht01 : t ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ht.1.le, ht.2⟩
  have h001 : (0 : ℝ) ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨le_rfl, zero_le_one⟩
  have h0s := coordLe_iff.mp (hφ.coordLe h001 hs01 hs.1)
  have hst := hφ.coordLe hs01 ht01 hs.2
  have hst' := coordLe_iff.mp hst
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, hφt, _⟩
  rw [hφ0] at h0s
  rw [hφt] at hst hst'
  rw [mem_box01_iff] at hx ⊢
  exact ⟨⟨⟨by simpa using h0s.1, hst'.1.trans hx.1.2⟩,
    ⟨by simpa using h0s.2, hst'.2.trans hx.2.2⟩⟩, hst⟩

/-- Interval integrability of the variational action integrand on subintervals of $[0, t]$. -/
theorem IsAdmissiblePathTo.intervalIntegrable_action {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    IntervalIntegrable
      (fun s ↦ f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s))
      volume a b := by
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφt, hderiv⟩
  have hφ' : IsAdmissiblePathTo t x φ := isAdmissiblePathTo_iff.mpr ⟨hac, hφ0, hφt, hderiv⟩
  have hsub01 : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha (hbt.trans ht.2)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    have := hac.continuousOn
    rw [uIcc_of_le zero_le_one] at this
    exact this.mono (Icc_subset_Icc ha (hbt.trans ht.2))
  have hfφ_cont : ContinuousOn (fun s ↦ f (φ s)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine hf.comp hφ_cont (fun s hs ↦ ?_)
    exact (hφ'.mem_box01_of_mem_Icc ht hx ⟨ha.trans hs.1, hs.2.trans hbt⟩).1
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hfφ_cont
  have hd0 : IntervalIntegrable (deriv (fun τ ↦ φ τ 0)) volume a b :=
    ((ac_coord_of_ac hac 0).mono hsub01).intervalIntegrable_deriv
  have hd1 : IntervalIntegrable (deriv (fun τ ↦ φ τ 1)) volume a b :=
    ((ac_coord_of_ac hac 1).mono hsub01).intervalIntegrable_deriv
  have hdom : IntervalIntegrable
      (fun s ↦ max M 0 * ((deriv (fun τ ↦ φ τ 0) s + deriv (fun τ ↦ φ τ 1) s) / 2))
      volume a b :=
    ((hd0.add hd1).div_const 2).const_mul (max M 0)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s))
      (volume.restrict (uIoc a b)) := by
    have hfm : AEStronglyMeasurable (fun s ↦ f (φ s)) (volume.restrict (uIoc a b)) := by
      rw [uIoc_of_le hab]
      exact (hfφ_cont.intervalIntegrable (μ := volume)).aestronglyMeasurable
    have hsq : Measurable (fun s ↦
        Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_deriv _).mul (measurable_deriv _))
    exact hfm.mul hsq.aestronglyMeasurable
  refine hdom.mono_fun hmeas ?_
  have hsub_meas : uIoc a b ⊆ unitInterval01 := by
    rw [uIoc_of_le hab, unitInterval01_def]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ha (hbt.trans ht.2))
  filter_upwards [ae_mono (Measure.restrict_mono hsub_meas le_rfl) hderiv,
    ae_restrict_mem measurableSet_uIoc] with s hs hs_mem
  have hs_uIcc : s ∈ uIcc a b := uIoc_subset_uIcc hs_mem
  have hfs : ‖f (φ s)‖ ≤ max M 0 := (hM s hs_uIcc).trans (le_max_left M 0)
  have hgeom : Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
      (deriv (fun τ ↦ φ τ 0) s + deriv (fun τ ↦ φ τ 1) s) / 2 := by
    have hsq := sq_nonneg (Real.sqrt (deriv (fun τ ↦ φ τ 0) s) -
      Real.sqrt (deriv (fun τ ↦ φ τ 1) s))
    rw [Real.sqrt_mul hs.1]
    nlinarith [Real.sq_sqrt hs.1, Real.sq_sqrt hs.2,
      Real.sqrt_nonneg (deriv (fun τ ↦ φ τ 0) s),
      Real.sqrt_nonneg (deriv (fun τ ↦ φ τ 1) s)]
  have hdom_nonneg : 0 ≤ max M 0 * ((deriv (fun τ ↦ φ τ 0) s + deriv (fun τ ↦ φ τ 1) s) / 2) :=
    mul_nonneg (le_max_right M 0) (by linarith [hs.1, hs.2])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs,
    Real.norm_of_nonneg hdom_nonneg]
  exact mul_le_mul hfs hgeom (Real.sqrt_nonneg _) (le_max_right M 0)

/-- Non-negativity of `pathActionOn` on subintervals when $f \ge 0$ on $[0, 1]^2$. -/
theorem pathActionOn_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    0 ≤ pathActionOn f a b φ := by
  rw [pathActionOn_def, intervalIntegral.integral_of_le hab]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs_Icc : s ∈ Set.Icc 0 t := ⟨ha.trans (le_of_lt hs.1), hs.2.trans hbt⟩
  exact mul_nonneg (hf_nonneg (φ s) (hφ.mem_box01_of_mem_Icc ht hx hs_Icc).1)
    (Real.sqrt_nonneg _)

/-- Additivity of `pathActionOn` across adjacent subintervals of $[0, t]$. -/
theorem pathActionOn_add_adjacent {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hct : c ≤ t) :
    pathActionOn f a b φ + pathActionOn f b c φ = pathActionOn f a c φ := by
  simp only [pathActionOn_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable_action hf ht hx ha hab (hbc.trans hct))
    (hφ.intervalIntegrable_action hf ht hx (ha.trans hab) hbc hct)

private lemma integral_sqrt_deriv_mul_le {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ s in a..b, Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
      Real.sqrt ((φ b 0 - φ a 0) * (φ b 1 - φ a 1)) := by
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, _, _, hderiv⟩
  have hsub01 : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha (hbt.trans ht.2)
  have hac0 := (ac_coord_of_ac hac 0).mono hsub01
  have hac1 := (ac_coord_of_ac hac 1).mono hsub01
  have hd0 := hac0.intervalIntegrable_deriv
  have hd1 := hac1.intervalIntegrable_deriv
  have hsq_int : IntervalIntegrable
      (fun s ↦ Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)) volume a b := by
    have hdom := (hd0.add hd1).div_const 2
    have hmeas : Measurable (fun s ↦
        Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_deriv _).mul (measurable_deriv _))
    refine hdom.mono_fun hmeas.aestronglyMeasurable ?_
    have hsub_meas : uIoc a b ⊆ unitInterval01 := by
      rw [uIoc_of_le hab, unitInterval01_def]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ha (hbt.trans ht.2))
    filter_upwards [ae_mono (Measure.restrict_mono hsub_meas le_rfl) hderiv] with s hs
    have hgeom : Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
        (deriv (fun τ ↦ φ τ 0) s + deriv (fun τ ↦ φ τ 1) s) / 2 := by
      rw [Real.sqrt_mul hs.1]
      nlinarith [sq_nonneg (Real.sqrt (deriv (fun τ ↦ φ τ 0) s) -
        Real.sqrt (deriv (fun τ ↦ φ τ 1) s)), Real.sq_sqrt hs.1, Real.sq_sqrt hs.2]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by linarith [hs.1, hs.2])]
    exact hgeom
  set A := φ b 0 - φ a 0
  set B := φ b 1 - φ a 1
  have ha01 : a ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha, (hab.trans hbt).trans ht.2⟩
  have hb01 : b ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨ha.trans hab, hbt.trans ht.2⟩
  have hA : 0 ≤ A := sub_nonneg.mpr (hφ.monotoneOn_coord 0 ha01 hb01 hab)
  have hB : 0 ≤ B := sub_nonneg.mpr (hφ.monotoneOn_coord 1 ha01 hb01 hab)
  have h_eps : ∀ η : ℝ, 0 < η →
      ∫ s in a..b, Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
        Real.sqrt ((A + η) * (B + η)) := by
    intro η hη
    have hAη : 0 < A + η := by linarith
    have hBη : 0 < B + η := by linarith
    have hden : 0 < 2 * Real.sqrt ((A + η) * (B + η)) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hAη hBη))
    have hlin_int : IntervalIntegrable
        (fun s ↦ (B + η) * deriv (fun τ ↦ φ τ 0) s + (A + η) * deriv (fun τ ↦ φ τ 1) s)
        volume a b :=
      (hd0.const_mul (B + η)).add (hd1.const_mul (A + η))
    have hmul_le :
        2 * Real.sqrt ((A + η) * (B + η)) *
          ∫ s in a..b, Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
        ∫ s in a..b,
          ((B + η) * deriv (fun τ ↦ φ τ 0) s + (A + η) * deriv (fun τ ↦ φ τ 1) s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hab
        (hsq_int.const_mul _) hlin_int ?_
      have hsub_meas : Icc a b ⊆ unitInterval01 := by
        rw [unitInterval01_def]
        exact Icc_subset_Icc ha (hbt.trans ht.2)
      filter_upwards [ae_mono (Measure.restrict_mono hsub_meas le_rfl) hderiv] with s hs
      have h1 : 0 ≤ (B + η) * deriv (fun τ ↦ φ τ 0) s := mul_nonneg hBη.le hs.1
      have h2 : 0 ≤ (A + η) * deriv (fun τ ↦ φ τ 1) s := mul_nonneg hAη.le hs.2
      have hprod : ((A + η) * (B + η)) *
          (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) =
          ((B + η) * deriv (fun τ ↦ φ τ 0) s) * ((A + η) * deriv (fun τ ↦ φ τ 1) s) := by ring
      have hsqrt_eq : Real.sqrt ((A + η) * (B + η)) *
          Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) =
          Real.sqrt ((B + η) * deriv (fun τ ↦ φ τ 0) s) *
            Real.sqrt ((A + η) * deriv (fun τ ↦ φ τ 1) s) := by
        rw [← Real.sqrt_mul (mul_nonneg hAη.le hBη.le), hprod, Real.sqrt_mul h1]
      nlinarith [sq_nonneg (Real.sqrt ((B + η) * deriv (fun τ ↦ φ τ 0) s) -
        Real.sqrt ((A + η) * deriv (fun τ ↦ φ τ 1) s)),
        Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hint_val :
        ∫ s in a..b,
          ((B + η) * deriv (fun τ ↦ φ τ 0) s + (A + η) * deriv (fun τ ↦ φ τ 1) s) =
        (B + η) * A + (A + η) * B := by
      rw [intervalIntegral.integral_add (hd0.const_mul _) (hd1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hac0.integral_deriv_eq_sub, hac1.integral_deriv_eq_sub]
    have htop : (B + η) * A + (A + η) * B ≤ 2 * ((A + η) * (B + η)) := by nlinarith
    have hcomb : 2 * Real.sqrt ((A + η) * (B + η)) *
        ∫ s in a..b, Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) ≤
        2 * Real.sqrt ((A + η) * (B + η)) * Real.sqrt ((A + η) * (B + η)) := by
      nlinarith [hmul_le, hint_val, htop, Real.mul_self_sqrt (mul_nonneg hAη.le hBη.le)]
    exact le_of_mul_le_mul_left hcomb hden
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt ((A + 1 / ((n : ℝ) + 1)) * (B + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (Real.sqrt (A * B))) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hAB : Tendsto (fun n : ℕ ↦ (A + 1 / ((n : ℝ) + 1)) * (B + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 ((A + 0) * (B + 0))) :=
      (tendsto_const_nhds.add h0).mul (tendsto_const_nhds.add h0)
    have hcomp := (Real.continuous_sqrt.tendsto ((A + 0) * (B + 0))).comp hAB
    simpa [Function.comp_def] using hcomp
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    h_eps _ (one_div_pos.mpr (Nat.cast_add_one_pos n)))

/-- Cauchy–Schwarz action bound on $[a, b]$: if $f(\varphi(s)) \le M$ on $[a, b]$, then
$\int_a^b f(\varphi(s)) \sqrt{\varphi_1'(s)\varphi_2'(s)} \, ds \le
M \sqrt{(\varphi_1(b) - \varphi_1(a))(\varphi_2(b) - \varphi_2(a))}$. -/
theorem pathActionOn_le_mul_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Set.Icc a b, f (φ s) ≤ M) :
    pathActionOn f a b φ ≤ M * Real.sqrt ((φ b 0 - φ a 0) * (φ b 1 - φ a 1)) := by
  have hsq_int : IntervalIntegrable
      (fun s ↦ Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)) volume a b := by
    simpa using hφ.intervalIntegrable_action (continuousOn_const (c := (1 : ℝ))) ht hx ha hab hbt
  rw [pathActionOn_def]
  calc ∫ s in a..b, f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)
      ≤ ∫ s in a..b, M * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) := by
        refine intervalIntegral.integral_mono_ae_restrict hab
          (hφ.intervalIntegrable_action hf ht hx ha hab hbt) (hsq_int.const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact mul_le_mul_of_nonneg_right (hM s hs) (Real.sqrt_nonneg _)
    _ = M * ∫ s in a..b, Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ M * Real.sqrt ((φ b 0 - φ a 0) * (φ b 1 - φ a 1)) :=
        mul_le_mul_of_nonneg_left (integral_sqrt_deriv_mul_le hφ ht ha hab hbt) hM0

/-- Cauchy–Schwarz bound $\int_0^t f(\varphi(s)) \sqrt{\varphi_1'\varphi_2'} \, ds \le
M \sqrt{x_1 x_2}$ for $\varphi \in \mathcal{A}(t, x)$ and $\lVert f \rVert_{L^\infty([0,1]^2)}
\le M$. -/
theorem pathActionOn_zero_t_le_mul_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {M : ℝ}
    (hM : ∀ z ∈ box01, ‖f z‖ ≤ M) :
    pathActionOn f 0 t φ ≤ M * Real.sqrt (x 0 * x 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f x)).trans (hM x hx)
  have h := pathActionOn_le_mul_sqrt hf hφ ht hx le_rfl ht.1.le le_rfl hM0 fun s hs ↦
    (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hM (φ s) (hφ.mem_box01_of_mem_Icc ht hx hs).1)
  rcases isAdmissiblePathTo_iff.mp hφ with ⟨_, hφ0, hφt, _⟩
  simpa [hφ0, hφt] using h

/-- The action values on $\mathcal{A}(t, x)$ are bounded above when $f$ is continuous on
$[0, 1]^2$. -/
theorem bddAbove_pathActionOn_admissiblePathTo {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) :
    BddAbove (pathActionOn f 0 t '' {φ | IsAdmissiblePathTo t x φ}) := by
  obtain ⟨M, hM⟩ := isCompact_box01.exists_bound_of_continuousOn hf
  refine ⟨M * Real.sqrt (x 0 * x 1), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact pathActionOn_zero_t_le_mul_sqrt hf hφ ht hx hM

/-- Non-negativity of `timeValueFunction` when $f \ge 0$ on $[0, 1]^2$. -/
theorem timeValueFunction_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) :
    0 ≤ timeValueFunction f t x := by
  rw [timeValueFunction_def]
  have hφ := isAdmissiblePathTo_straightLinePath ht hx
  exact (pathActionOn_nonneg hf_nonneg hφ ht hx le_rfl ht.1.le le_rfl).trans
    (le_csSup (bddAbove_pathActionOn_admissiblePathTo hf ht hx) ⟨_, hφ, rfl⟩)

/-- Upper bound $u(t, x) \le M \sqrt{x_1 x_2}$ for $\lVert f \rVert_{L^\infty([0,1]^2)} \le M$. -/
theorem timeValueFunction_le_mul_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {M : ℝ}
    (hM : ∀ z ∈ box01, ‖f z‖ ≤ M) :
    timeValueFunction f t x ≤ M * Real.sqrt (x 0 * x 1) := by
  rw [timeValueFunction_def]
  refine csSup_le ((admissiblePathTo_nonempty ht hx).image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact pathActionOn_zero_t_le_mul_sqrt hf hφ ht hx hM

/-- Non-negativity of `valueFunction` on $[0, 1]^2$. -/
theorem valueFunction_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) (hf_nonneg : ∀ z ∈ box01, 0 ≤ f z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01) :
    0 ≤ valueFunction f x := by
  rw [valueFunction_def]
  exact timeValueFunction_nonneg hf hf_nonneg ⟨zero_lt_one, le_rfl⟩ hx

/-- Upper bound $u(x) \le M \sqrt{x_1 x_2}$ on $[0, 1]^2$. -/
theorem valueFunction_le_mul_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ box01)
    {M : ℝ} (hM : ∀ z ∈ box01, ‖f z‖ ≤ M) :
    valueFunction f x ≤ M * Real.sqrt (x 0 * x 1) := by
  rw [valueFunction_def]
  exact timeValueFunction_le_mul_sqrt hf ⟨zero_lt_one, le_rfl⟩ hx hM

/-! ### Section 3: Affine Rescaling, Concatenation, and Time-Independence -/

/-- Congruence of `pathActionOn` when two trajectories agree on the open subinterval $(a, b)$. -/
theorem pathActionOn_congr_Ioo {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (heq : ∀ s ∈ Set.Ioo a b, φ s = ψ s) :
    pathActionOn f a b φ = pathActionOn f a b ψ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [pathActionOn_def]
  · rw [pathActionOn_def, pathActionOn_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hneb : ∀ᵐ s : ℝ, s ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hneb] with s hsb hs_mem
    rw [uIoc_of_le hab] at hs_mem
    have hs : s ∈ Set.Ioo a b := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hsb⟩
    have hnhds : φ =ᶠ[𝓝 s] ψ := Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) heq
    have hd0 : deriv (fun τ ↦ φ τ 0) s = deriv (fun τ ↦ ψ τ 0) s :=
      (hnhds.fun_comp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)).deriv_eq
    have hd1 : deriv (fun τ ↦ φ τ 1) s = deriv (fun τ ↦ ψ τ 1) s :=
      (hnhds.fun_comp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)).deriv_eq
    rw [heq s hs, hd0, hd1]

/-- Affine reparametrisation invariance of `pathActionOn` on subintervals. -/
theorem pathActionOn_affine_comp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsAdmissiblePathTo t x φ)
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hcd : c < d) :
    let θ : ℝ → ℝ := fun u ↦ a + (b - a) / (d - c) * (u - c)
    pathActionOn f c d (φ ∘ θ) = pathActionOn f a b φ := by
  intro θ
  rcases hab.eq_or_lt with rfl | hlt
  · have hconst : ∀ u ∈ Set.Ioo c d, (φ ∘ θ) u = φ a := by
      intro u _
      simp [θ]
    rw [pathActionOn_congr_Ioo hcd.le hconst]
    simp [pathActionOn_def]
  · set r := (b - a) / (d - c)
    have hr : 0 < r := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hcd)
    have hθ_ac : AbsolutelyContinuousOnInterval θ c d :=
      (ContDiff.contDiffOn (contDiff_const.add
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))).absolutelyContinuousOnInterval
    have hθ_mono : MonotoneOn θ (Set.Icc c d) := by
      intro u₁ _ u₂ _ hu
      change a + r * (u₁ - c) ≤ a + r * (u₂ - c)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hu c) hr.le) a
    have hθ_c : θ c = a := by simp [θ]
    have hθ_d : θ d = b := by
      change a + (b - a) / (d - c) * (d - c) = b
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne'), add_sub_cancel]
    have hθ_map : MapsTo θ (Set.Icc c d) (uIcc a b) := by
      rw [uIcc_of_le hlt.le, ← hθ_c, ← hθ_d]
      intro u hu
      exact ⟨hθ_mono ⟨le_rfl, hcd.le⟩ hu hu.1, hθ_mono hu ⟨hcd.le, le_rfl⟩ hu.2⟩
    rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, _, _, _⟩
    have hsub01 : uIcc a b ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hlt.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha (hbt.trans ht.2)
    have hac0 := (ac_coord_of_ac hac 0).mono hsub01
    have hac1 := (ac_coord_of_ac hac 1).mono hsub01
    have hd0 := hac0.ae_deriv_comp_of_monotoneOn hθ_ac hcd.le hθ_mono hθ_map
    have hd1 := hac1.ae_deriv_comp_of_monotoneOn hθ_ac hcd.le hθ_mono hθ_map
    set g : ℝ → ℝ := fun s ↦
      f (φ s) * Real.sqrt (deriv (fun τ ↦ φ τ 0) s * deriv (fun τ ↦ φ τ 1) s)
    have hg_int : IntervalIntegrable g volume (θ c) (θ d) := by
      rw [hθ_c, hθ_d]
      exact hφ.intervalIntegrable_action hf ht hx ha hlt.le hbt
    have hsub := hθ_ac.integral_deriv_smul_comp_of_monotoneOn hcd.le hθ_mono hg_int
    rw [hθ_c, hθ_d] at hsub
    rw [pathActionOn_def, pathActionOn_def, ← hsub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd0, hd1] with u hu0 hu1 hu_mem
    have hu_uIcc : u ∈ uIcc c d := uIoc_subset_uIcc hu_mem
    have hθ_deriv : deriv θ u = r := by
      have : HasDerivAt θ r u := by
        simpa [θ, r] using ((hasDerivAt_id u).sub_const c).const_mul r |>.const_add a
      exact this.deriv
    have heq0 := hu0 hu_uIcc
    have heq1 := hu1 hu_uIcc
    change f (φ (θ u)) * Real.sqrt (deriv ((fun τ ↦ φ τ 0) ∘ θ) u *
      deriv ((fun τ ↦ φ τ 1) ∘ θ) u) = deriv θ u • g (θ u)
    rw [heq0, heq1, hθ_deriv]
    simp only [g, smul_eq_mul]
    have hmul_eq : (r * deriv (fun τ ↦ φ τ 0) (θ u)) * (r * deriv (fun τ ↦ φ τ 1) (θ u)) =
        r ^ 2 * (deriv (fun τ ↦ φ τ 0) (θ u) * deriv (fun τ ↦ φ τ 1) (θ u)) := by ring
    rw [hmul_eq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring

/-- Time-independence of the value function: $u(t, x) = u(1, x)$ for all $t \in (0, 1]$ and
$x \in [0, 1]^2$. -/
theorem timeValueFunction_eq_valueFunction {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f box01) {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ Set.Ioc 0 1) (hx : x ∈ box01) :
    timeValueFunction f t x = valueFunction f x := by
  rw [valueFunction_def]
  have ht1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  apply le_antisymm
  · rw [timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ht hx).image _) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ t then φ s else x
    have hγ : IsAdmissiblePathTo 1 x γ := by
      rcases isAdmissiblePathTo_iff.mp hφ with ⟨hac, hφ0, hφt, _⟩
      rw [isAdmissiblePathTo_iff]
      have hac1 : AbsolutelyContinuousOnInterval γ 0 t := by
        refine (hac.mono (by
          rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc le_rfl ht.2)).congr ?_
        intro s hs
        rw [uIcc_of_le ht.1.le] at hs
        dsimp [γ]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h).symm
      have hac2 : AbsolutelyContinuousOnInterval γ t 1 := by
        refine (ContDiffOn.absolutelyContinuousOnInterval
          (contDiffOn_const (c := x))).congr ?_
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        dsimp [γ]
        split_ifs with hst
        · rw [le_antisymm hst hs.1, hφt]
        · rfl
      have hγ_mono : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ τ i) unitInterval01 := by
        intro i a ha b hb hab
        rw [mem_unitInterval01_iff] at ha hb
        dsimp [γ]
        split_ifs with hat hbt hbt'
        · exact hφ.monotoneOn_coord i
            (mem_unitInterval01_iff.mpr ha) (mem_unitInterval01_iff.mpr hb) hab
        · have h := hφ.monotoneOn_coord i (mem_unitInterval01_iff.mpr ha)
            (mem_unitInterval01_iff.mpr ⟨ht.1.le, ht.2⟩) hat
          change φ a i ≤ φ t i at h
          rwa [hφt] at h
        · exact absurd (hab.trans hbt') hat
        · exact le_rfl
      refine ⟨hac1.trans hac2, by simp [γ, ht.1.le, hφ0], ?_,
        ae_deriv_nonneg_of_monotoneOn (hγ_mono 0) (hγ_mono 1)⟩
      dsimp [γ]
      split_ifs with h1t
      · have h1eq : (1 : ℝ) = t := le_antisymm h1t ht.2
        rw [h1eq, hφt]
      · rfl
    have hact : pathActionOn f 0 t φ = pathActionOn f 0 1 γ := by
      have h1 : pathActionOn f 0 t γ = pathActionOn f 0 t φ :=
        pathActionOn_congr_Ioo ht.1.le fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h
      have h2 : pathActionOn f t 1 γ = 0 := by
        rw [pathActionOn_congr_Ioo ht.2 (ψ := fun _ ↦ x) fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)]
        simp [pathActionOn_def]
      rw [← pathActionOn_add_adjacent hf hγ ht1 hx le_rfl ht.1.le ht.2 le_rfl, h1, h2, add_zero]
    rw [hact, timeValueFunction_def]
    exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf ht1 hx) ⟨γ, hγ, rfl⟩
  · rw [timeValueFunction_def]
    refine csSup_le ((admissiblePathTo_nonempty ht1 hx).image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    let θ : ℝ → ℝ := fun s ↦ 0 + (1 - 0) / (t - 0) * (s - 0)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ t then ψ (θ s) else x
    have hθ_eq : ∀ s, θ s = (1 / t) * s := fun s ↦ by simp [θ]
    have hθ_t : θ t = 1 := by rw [hθ_eq, one_div, inv_mul_cancel₀ ht.1.ne']
    have hγ : IsAdmissiblePathTo t x γ := by
      rcases isAdmissiblePathTo_iff.mp hψ with ⟨hac, hψ0, hψ1, _⟩
      rw [isAdmissiblePathTo_iff]
      have hθ_map : MapsTo (fun s ↦ (1 / t) * s + 0) (uIcc 0 t) (uIcc 0 1) := by
        rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
        intro s hs
        have hnonneg : 0 ≤ (1 / t) * s + 0 := by
          have := ht.1
          have := hs.1
          positivity
        refine ⟨hnonneg, ?_⟩
        change (1 / t) * s + 0 ≤ 1
        rw [add_zero, one_div, inv_mul_le_iff₀ ht.1, mul_one]
        exact hs.2
      have hac1 : AbsolutelyContinuousOnInterval γ 0 t := by
        refine (hac.comp_affine (1 / t) 0 hθ_map).congr ?_
        intro s hs
        rw [uIcc_of_le ht.1.le] at hs
        dsimp [γ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, hθ_eq]
        simp
      have hac2 : AbsolutelyContinuousOnInterval γ t 1 := by
        refine (ContDiffOn.absolutelyContinuousOnInterval
          (contDiffOn_const (c := x))).congr ?_
        intro s hs
        rw [uIcc_of_le ht.2] at hs
        dsimp [γ]
        split_ifs with hst
        · rw [le_antisymm hst hs.1, hθ_t, hψ1]
        · rfl
      have hγ_mono : ∀ i : Fin 2, MonotoneOn (fun τ ↦ γ τ i) unitInterval01 := by
        intro i a ha b hb hab
        rw [mem_unitInterval01_iff] at ha hb
        have hθ_mem : ∀ s, 0 ≤ s → s ≤ t → θ s ∈ unitInterval01 := by
          intro s hs0 hst
          rw [mem_unitInterval01_iff, hθ_eq]
          refine ⟨mul_nonneg (one_div_nonneg.mpr ht.1.le) hs0, ?_⟩
          rw [one_div, inv_mul_le_iff₀ ht.1, mul_one]
          exact hst
        dsimp [γ]
        split_ifs with hat hbt hbt'
        · refine hψ.monotoneOn_coord i (hθ_mem a ha.1 hat) (hθ_mem b hb.1 hbt) ?_
          rw [hθ_eq, hθ_eq]
          exact mul_le_mul_of_nonneg_left hab (one_div_nonneg.mpr ht.1.le)
        · have h := hψ.monotoneOn_coord i (hθ_mem a ha.1 hat)
            (mem_unitInterval01_iff.mpr ⟨zero_le_one, le_rfl⟩)
            (mem_unitInterval01_iff.mp (hθ_mem a ha.1 hat)).2
          simpa [hψ1] using h
        · exact absurd (hab.trans hbt') hat
        · exact le_rfl
      refine ⟨hac1.trans hac2, by simp [γ, θ, ht.1.le, hψ0], by simp [γ, hθ_t, hψ1],
        ae_deriv_nonneg_of_monotoneOn (hγ_mono 0) (hγ_mono 1)⟩
    have hact : pathActionOn f 0 1 ψ = pathActionOn f 0 t γ := by
      have h1 : pathActionOn f 0 t γ = pathActionOn f 0 t (ψ ∘ θ) :=
        pathActionOn_congr_Ioo ht.1.le fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h
      rw [h1, pathActionOn_affine_comp hf hψ ht1 hx le_rfl zero_le_one le_rfl ht.1]
    rw [hact, timeValueFunction_def]
    exact le_csSup (bddAbove_pathActionOn_admissiblePathTo hf ht hx) ⟨γ, hγ, rfl⟩

end Papers.arxiv_2103_16537
