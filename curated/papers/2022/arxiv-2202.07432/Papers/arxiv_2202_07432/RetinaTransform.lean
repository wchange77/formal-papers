module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi and J. Petkovic,
   "A precortical module for robust CNNs to light variations",
   arXiv:2202.07432 (v1), https://arxiv.org/abs/2202.07432. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hemiretinal and Ganglionic Receptive Fields (`arXiv:2202.07432v1`, Section 3 & Appendix A)

This module formalizes the mathematical model of the early visual pathway (hemiretinal
receptorial layer, ganglionic layer, and center-surround integral transform) from Section 3
(`\label{vp-sec}`) and Appendix A (`\label{app-sec1}`) of R. Fioresi and J. Petkovic,
*"A precortical module for robust CNNs to light variations"* (`arXiv:2202.07432v1`):

1. **Planar domains and receptorial activation fields (`\label{hem-rec}`)**:
   - Models the planar retinal and ganglionic layers inside `Euc2 := EuclideanSpace ℝ (Fin 2)`
     with compact simply connected domains (`IsCompactSimplyConnected`) and bounded receptorial
     activation fields `R : E → ℝ` (`IsBoundedField`, `IsBoundedBetween`), together with zero
     extension `extendByZero E R : Euc2 → ℝ` outside `E`.
2. **Center-surround receptive fields and ganglionic transform (`\label{gan-rec}`)**:
   - Defines the closed receptive disc `receptiveDisc ρ p = Metric.closedBall p ρ`, the
     center-surround kernel `centerSurroundKernel ρ ε onCenter p w` taking value `±1` on the
     inner disc `(u - x)² + (v - y)² ≤ (ρ - ε)²` and `∓1` on the inhibitory crown
     `(ρ - ε)² < (u - x)² + (v - y)² ≤ ρ²`, and its two-disc indicator decomposition
     `centerSurroundKernel_eq_indicator_sub` for `0 ≤ ε ≤ ρ`.
   - Defines the ganglionic activation field `ganglionicActivation G ρ ε onCenter R` along an
     isometry `G : E ≃ᵢ Etilde` between the receptorial layer `E` and ganglionic layer `Etilde`.
3. **Lipschitz regularity (`\label{lipschitz-prop}` & Appendix A Proposition)**:
   - Proves the planar closed-ball set-difference volume bound
     `volume.real (Metric.closedBall p r \ Metric.closedBall q r) ≤ 2 * Real.pi * r * ‖p - q‖`
     and deduces Lipschitz continuity of `planarCenterSurroundTransform`,
     `receptorIntegralTransform`, and `ganglionicActivation` with explicit constant
     `2 * Real.pi * (3 * ρ - 2 * ε) * (M - N)`.
4. **Appendix A proof-step counterexamples and sharp repairs**:
   - Formalizes concrete Euclidean counterexamples showing why strict `<` at `p = q` in
     `\eqref{eq-lipsch}`, empty set differences for `‖p - q‖ > 2 * ρ`, and omitting the kernel
     `K` inside the integral fail, alongside their repaired statements.

## Main declarations

* `Papers.arxiv_2202_07432.PrecorticalVision.Euc2`,
  `Papers.arxiv_2202_07432.PrecorticalVision.euclideanVec`,
  `Papers.arxiv_2202_07432.PrecorticalVision.coordX`,
  `Papers.arxiv_2202_07432.PrecorticalVision.coordY`,
  `Papers.arxiv_2202_07432.PrecorticalVision.IsCompactSimplyConnected`
* `Papers.arxiv_2202_07432.PrecorticalVision.extendByZero`,
  `Papers.arxiv_2202_07432.PrecorticalVision.IsBoundedField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.IsBoundedBetween`
* `Papers.arxiv_2202_07432.PrecorticalVision.receptiveDisc`,
  `Papers.arxiv_2202_07432.PrecorticalVision.centerSurroundSign`,
  `Papers.arxiv_2202_07432.PrecorticalVision.centerSurroundKernel`,
  `Papers.arxiv_2202_07432.PrecorticalVision.centerSurroundKernel_eq_indicator_sub`
* `Papers.arxiv_2202_07432.PrecorticalVision.planarCenterSurroundTransform`,
  `Papers.arxiv_2202_07432.PrecorticalVision.receptorIntegralTransform`,
  `Papers.arxiv_2202_07432.PrecorticalVision.ganglionicActivation`,
  `Papers.arxiv_2202_07432.PrecorticalVision.ganglionicActivation_apply`
* `Papers.arxiv_2202_07432.PrecorticalVision.volume_real_closedBall_diff_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_planarCenterSurroundTransform_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_planarCenterSurroundTransform`,
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_ganglionicActivation_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_ganglionicActivation`
* `Papers.arxiv_2202_07432.PrecorticalVision.not_strict_lipschitz_at_diag`,
  `Papers.arxiv_2202_07432.PrecorticalVision.disjoint_closedBalls_diff_nonempty`,
  `Papers.arxiv_2202_07432.PrecorticalVision.not_bound_by_outer_diff_volume`

## Source correspondence

* Section 3, Eq. (1): `Papers.arxiv_2202_07432.PrecorticalVision.IsCompactSimplyConnected`,
  `Papers.arxiv_2202_07432.PrecorticalVision.IsBoundedField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.extendByZero`.
* Section 3, Eq. (2): `Papers.arxiv_2202_07432.PrecorticalVision.receptiveDisc`,
  `Papers.arxiv_2202_07432.PrecorticalVision.centerSurroundKernel`,
  `Papers.arxiv_2202_07432.PrecorticalVision.ganglionicActivation`,
  `Papers.arxiv_2202_07432.PrecorticalVision.ganglionicActivation_apply`.
* Section 3, Proposition 3.1:
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_ganglionicActivation_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_ganglionicActivation`.
* Appendix A, Proposition A.1 & Eq. (5):
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_receptorIntegralTransform_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_receptorIntegralTransform`,
  `Papers.arxiv_2202_07432.PrecorticalVision.not_strict_lipschitz_at_diag`,
  `Papers.arxiv_2202_07432.PrecorticalVision.disjoint_closedBalls_diff_nonempty`,
  `Papers.arxiv_2202_07432.PrecorticalVision.not_bound_by_outer_diff_volume`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2202_07432.PrecorticalVision

/-- The two-dimensional Euclidean plane `ℝ²` carrying the retinal, ganglionic, and cortical
domains. -/
abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar point `(x, y)` in `Euc2`. -/
noncomputable def euclideanVec (x y : ℝ) : Euc2 :=
  WithLp.toLp 2 ![x, y]

/-- First Cartesian coordinate `x` of a planar point. -/
def coordX (p : Euc2) : ℝ := p 0

/-- Second Cartesian coordinate `y` of a planar point. -/
def coordY (p : Euc2) : ℝ := p 1

theorem coordX_def (p : Euc2) : coordX p = p 0 := rfl

theorem coordY_def (p : Euc2) : coordY p = p 1 := rfl

@[simp]
theorem euclideanVec_apply_zero (x y : ℝ) : euclideanVec x y 0 = x := by
  simp [euclideanVec]

@[simp]
theorem euclideanVec_apply_one (x y : ℝ) : euclideanVec x y 1 = y := by
  simp [euclideanVec]

@[simp]
theorem coordX_euclideanVec (x y : ℝ) : coordX (euclideanVec x y) = x := by
  simp [coordX]

@[simp]
theorem coordY_euclideanVec (x y : ℝ) : coordY (euclideanVec x y) = y := by
  simp [coordY]

@[simp]
theorem euclideanVec_coordX_coordY (p : Euc2) : euclideanVec (coordX p) (coordY p) = p := by
  ext i
  fin_cases i <;> simp [coordX, coordY]

/-- Squared Euclidean norm in `Euc2` expanded in Cartesian coordinates. -/
theorem norm_sq_eq_coord (p : Euc2) :
    ‖p‖ ^ 2 = coordX p ^ 2 + coordY p ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Squared Euclidean distance between two planar points in Cartesian coordinates. -/
theorem norm_sub_sq_eq_coord (p q : Euc2) :
    ‖q - p‖ ^ 2 = (coordX q - coordX p) ^ 2 + (coordY q - coordY p) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Membership in a closed Euclidean disc of radius `ρ ≥ 0` in Cartesian coordinates. -/
theorem mem_closedBall_iff_coord_sq {p w : Euc2} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    w ∈ Metric.closedBall p ρ ↔
      (coordX w - coordX p) ^ 2 + (coordY w - coordY p) ^ 2 ≤ ρ ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hρ, norm_sub_sq_eq_coord]

/-- A compact simply connected planar domain `E ⊂ ℝ²`, modeling the hemiretinal receptorial layer,
the ganglionic layer, or the retinotopic cortical domain. -/
def IsCompactSimplyConnected (E : Set Euc2) : Prop :=
  IsCompact E ∧ SimplyConnectedSpace E

theorem isCompactSimplyConnected_def (E : Set Euc2) :
    IsCompactSimplyConnected E ↔ IsCompact E ∧ SimplyConnectedSpace E :=
  Iff.rfl

/-- Any nonempty closed Euclidean disc `Metric.closedBall c r` (`r ≥ 0`) is a compact simply
connected planar domain. -/
theorem isCompactSimplyConnected_closedBall (c : Euc2) {r : ℝ} (hr : 0 ≤ r) :
    IsCompactSimplyConnected (Metric.closedBall c r) := by
  refine ⟨isCompact_closedBall c r, ?_⟩
  have hne : (Metric.closedBall c r).Nonempty := ⟨c, Metric.mem_closedBall_self hr⟩
  have hcontr : ContractibleSpace (Metric.closedBall c r) :=
    (convex_closedBall c r).contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

/-- Extension of a receptorial field `R : E → ℝ` by `0` outside the planar domain `E`. -/
noncomputable def extendByZero (E : Set Euc2) (R : E → ℝ) (w : Euc2) : ℝ :=
  Function.extend Subtype.val R (fun _ ↦ 0) w

theorem extendByZero_def (E : Set Euc2) (R : E → ℝ) (w : Euc2) :
    extendByZero E R w = Function.extend Subtype.val R (fun _ ↦ 0) w :=
  rfl

@[simp]
theorem extendByZero_of_mem {E : Set Euc2} (R : E → ℝ) {w : Euc2} (hw : w ∈ E) :
    extendByZero E R w = R ⟨w, hw⟩ :=
  Subtype.val_injective.extend_apply R (fun _ ↦ 0) ⟨w, hw⟩

@[simp]
theorem extendByZero_of_notMem {E : Set Euc2} (R : E → ℝ) {w : Euc2} (hw : w ∉ E) :
    extendByZero E R w = 0 := by
  apply Function.extend_apply'
  rintro ⟨x, rfl⟩
  exact hw x.2

/-- Boundedness of a real-valued activation field `R : E → ℝ`. -/
def IsBoundedField {E : Set Euc2} (R : E → ℝ) : Prop :=
  ∃ M : ℝ, ∀ w : E, |R w| ≤ M

theorem isBoundedField_def {E : Set Euc2} (R : E → ℝ) :
    IsBoundedField R ↔ ∃ M : ℝ, ∀ w : E, |R w| ≤ M :=
  Iff.rfl

/-- Two-sided scalar bounds `N ≤ R(w) ≤ M` on a domain `E`. -/
def IsBoundedBetween {E : Set Euc2} (R : E → ℝ) (N M : ℝ) : Prop :=
  ∀ w : E, N ≤ R w ∧ R w ≤ M

theorem isBoundedBetween_def {E : Set Euc2} (R : E → ℝ) (N M : ℝ) :
    IsBoundedBetween R N M ↔ ∀ w : E, N ≤ R w ∧ R w ≤ M :=
  Iff.rfl

theorem isBoundedField_iff_exists_bounds {E : Set Euc2} (R : E → ℝ) :
    IsBoundedField R ↔ ∃ N M : ℝ, IsBoundedBetween R N M := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨-M, M, fun w ↦ abs_le.mp (hM w)⟩
  · rintro ⟨N, M, hNM⟩
    refine ⟨max |N| |M|, fun w ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hNM w
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -max |N| |M| ≤ -|N| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le N]
    · exact h2.trans ((le_abs_self M).trans (le_max_right _ _))

/-- Zero-extension preserves two-sided bounds after adjoining `0` to `[N, M]`. -/
theorem extendByZero_bounds {E : Set Euc2} {R : E → ℝ} {N M : ℝ}
    (hNM : IsBoundedBetween R N M) (w : Euc2) :
    min N 0 ≤ extendByZero E R w ∧ extendByZero E R w ≤ max M 0 := by
  by_cases hw : w ∈ E
  · rw [extendByZero_of_mem R hw]
    exact ⟨(min_le_left N 0).trans (hNM ⟨w, hw⟩).1, (hNM ⟨w, hw⟩).2.trans (le_max_left M 0)⟩
  · rw [extendByZero_of_notMem R hw]
    exact ⟨min_le_right N 0, le_max_right M 0⟩

/-- The closed receptive disc `U_ρ(x, y) = {(u, v) ∈ ℝ² : (u - x)² + (v - y)² ≤ ρ²}`. -/
noncomputable def receptiveDisc (ρ : ℝ) (p : Euc2) : Set Euc2 :=
  Metric.closedBall p ρ

theorem receptiveDisc_def (ρ : ℝ) (p : Euc2) :
    receptiveDisc ρ p = Metric.closedBall p ρ :=
  rfl

@[simp]
theorem mem_receptiveDisc_iff {ρ : ℝ} {p w : Euc2} :
    w ∈ receptiveDisc ρ p ↔ ‖w - p‖ ≤ ρ := by
  rw [receptiveDisc_def, Metric.mem_closedBall, dist_eq_norm]

theorem mem_receptiveDisc_iff_coord_sq {p w : Euc2} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    w ∈ receptiveDisc ρ p ↔
      (coordX w - coordX p) ^ 2 + (coordY w - coordY p) ^ 2 ≤ ρ ^ 2 :=
  mem_closedBall_iff_coord_sq hρ

/-- Polarity sign `±1` for on-center/off-surround (`true ↦ 1`) versus off-center/on-surround
(`false ↦ -1`) receptive fields. -/
def centerSurroundSign (onCenter : Bool) : ℝ :=
  if onCenter then 1 else -1

theorem centerSurroundSign_def (onCenter : Bool) :
    centerSurroundSign onCenter = if onCenter then 1 else -1 :=
  rfl

@[simp]
theorem centerSurroundSign_true : centerSurroundSign true = 1 := rfl

@[simp]
theorem centerSurroundSign_false : centerSurroundSign false = -1 := rfl

@[simp]
theorem abs_centerSurroundSign (onCenter : Bool) : |centerSurroundSign onCenter| = 1 := by
  cases onCenter <;> simp [centerSurroundSign]

/-- Center-surround receptive field kernel `K` centered at `p` and evaluated at `w`:
takes value `±1` on the inner disc `U_{ρ - ε}(p)` and `∓1` on the surrounding crown
`U_ρ(p) \ U_{ρ - ε}(p)`. -/
noncomputable def centerSurroundKernel (ρ ε : ℝ) (onCenter : Bool) (p w : Euc2) : ℝ :=
  (Metric.closedBall p (ρ - ε)).indicator (fun _ ↦ centerSurroundSign onCenter) w +
    (Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε)).indicator
      (fun _ ↦ -centerSurroundSign onCenter) w

theorem centerSurroundKernel_def (ρ ε : ℝ) (onCenter : Bool) (p w : Euc2) :
    centerSurroundKernel ρ ε onCenter p w =
      (Metric.closedBall p (ρ - ε)).indicator (fun _ ↦ centerSurroundSign onCenter) w +
        (Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε)).indicator
          (fun _ ↦ -centerSurroundSign onCenter) w :=
  rfl

theorem centerSurroundKernel_of_mem_inner {ρ ε : ℝ} {onCenter : Bool} {p w : Euc2}
    (hw : w ∈ Metric.closedBall p (ρ - ε)) :
    centerSurroundKernel ρ ε onCenter p w = centerSurroundSign onCenter := by
  have hnot : w ∉ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := fun h ↦ h.2 hw
  simp [centerSurroundKernel, Set.indicator_of_mem hw, Set.indicator_of_notMem hnot]

theorem centerSurroundKernel_of_mem_sdiff {ρ ε : ℝ} {onCenter : Bool} {p w : Euc2}
    (hnot : w ∉ Metric.closedBall p (ρ - ε)) (hmem : w ∈ Metric.closedBall p ρ) :
    centerSurroundKernel ρ ε onCenter p w = -centerSurroundSign onCenter := by
  have hsdiff : w ∈ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := ⟨hmem, hnot⟩
  simp [centerSurroundKernel, Set.indicator_of_notMem hnot, Set.indicator_of_mem hsdiff]

theorem centerSurroundKernel_of_notMem_outer {ρ ε : ℝ} {onCenter : Bool} {p w : Euc2}
    (hε : 0 ≤ ε) (hnot : w ∉ Metric.closedBall p ρ) :
    centerSurroundKernel ρ ε onCenter p w = 0 := by
  have hsub : Metric.closedBall p (ρ - ε) ⊆ Metric.closedBall p ρ :=
    Metric.closedBall_subset_closedBall (sub_le_self ρ hε)
  have hnot1 : w ∉ Metric.closedBall p (ρ - ε) := fun h ↦ hnot (hsub h)
  have hnot2 : w ∉ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := fun h ↦ hnot h.1
  simp [centerSurroundKernel, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]

theorem centerSurroundKernel_of_inner {ρ ε : ℝ} {onCenter : Bool} {p w : Euc2}
    (hερ : ε ≤ ρ)
    (hw : (coordX w - coordX p) ^ 2 + (coordY w - coordY p) ^ 2 ≤ (ρ - ε) ^ 2) :
    centerSurroundKernel ρ ε onCenter p w = centerSurroundSign onCenter :=
  centerSurroundKernel_of_mem_inner
    ((mem_closedBall_iff_coord_sq (sub_nonneg.mpr hερ)).mpr hw)

theorem centerSurroundKernel_of_annulus {ρ ε : ℝ} {onCenter : Bool} {p w : Euc2}
    (hε : 0 ≤ ε) (hερ : ε ≤ ρ)
    (hgt : (ρ - ε) ^ 2 < (coordX w - coordX p) ^ 2 + (coordY w - coordY p) ^ 2)
    (hle : (coordX w - coordX p) ^ 2 + (coordY w - coordY p) ^ 2 ≤ ρ ^ 2) :
    centerSurroundKernel ρ ε onCenter p w = -centerSurroundSign onCenter := by
  have hnot : w ∉ Metric.closedBall p (ρ - ε) := by
    rw [mem_closedBall_iff_coord_sq (sub_nonneg.mpr hερ)]
    exact not_le.mpr hgt
  have hmem : w ∈ Metric.closedBall p ρ :=
    (mem_closedBall_iff_coord_sq (hε.trans hερ)).mpr hle
  exact centerSurroundKernel_of_mem_sdiff hnot hmem

/-- When `0 ≤ ε`, the center-surround kernel decomposes as a linear combination of the
indicator functions of `U_{ρ - ε}(p)` and `U_ρ(p)`. -/
theorem centerSurroundKernel_eq_indicator_sub {ρ ε : ℝ} (hε : 0 ≤ ε)
    (onCenter : Bool) (p w : Euc2) :
    centerSurroundKernel ρ ε onCenter p w =
      (2 * centerSurroundSign onCenter) * (Metric.closedBall p (ρ - ε)).indicator 1 w -
        centerSurroundSign onCenter * (Metric.closedBall p ρ).indicator 1 w := by
  have hsub : Metric.closedBall p (ρ - ε) ⊆ Metric.closedBall p ρ :=
    Metric.closedBall_subset_closedBall (sub_le_self ρ hε)
  by_cases h1 : w ∈ Metric.closedBall p (ρ - ε)
  · have h2 : w ∈ Metric.closedBall p ρ := hsub h1
    rw [centerSurroundKernel_of_mem_inner h1, Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, Pi.one_apply, mul_one]
    ring
  · by_cases h2 : w ∈ Metric.closedBall p ρ
    · rw [centerSurroundKernel_of_mem_sdiff h1 h2, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Pi.one_apply]
      ring
    · rw [centerSurroundKernel_of_notMem_outer hε h2, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2]
      ring

theorem measurable_centerSurroundKernel (ρ ε : ℝ) (onCenter : Bool) (p : Euc2) :
    Measurable (centerSurroundKernel ρ ε onCenter p) := by
  unfold centerSurroundKernel
  exact (measurable_const.indicator measurableSet_closedBall).add
    (measurable_const.indicator (measurableSet_closedBall.diff measurableSet_closedBall))

theorem abs_centerSurroundKernel_le_one (ρ ε : ℝ) (onCenter : Bool) (p w : Euc2) :
    |centerSurroundKernel ρ ε onCenter p w| ≤ 1 := by
  unfold centerSurroundKernel
  by_cases h1 : w ∈ Metric.closedBall p (ρ - ε)
  · have hnot : w ∉ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := fun h ↦ h.2 h1
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem hnot]
  · by_cases h2 : w ∈ Metric.closedBall p ρ
    · have hsdiff : w ∈ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := ⟨h2, h1⟩
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem hsdiff]
    · have hnot : w ∉ Metric.closedBall p ρ \ Metric.closedBall p (ρ - ε) := fun h ↦ h2 h.1
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot]

/-- Planar center-surround integral transform `S(p) = ∫_{U_ρ(p)} K_p(w) S(w) dw`. -/
noncomputable def planarCenterSurroundTransform
    (ρ ε : ℝ) (onCenter : Bool) (S : Euc2 → ℝ) (p : Euc2) : ℝ :=
  ∫ w in Metric.closedBall p ρ, centerSurroundKernel ρ ε onCenter p w * S w

theorem planarCenterSurroundTransform_def
    (ρ ε : ℝ) (onCenter : Bool) (S : Euc2 → ℝ) (p : Euc2) :
    planarCenterSurroundTransform ρ ε onCenter S p =
      ∫ w in Metric.closedBall p ρ, centerSurroundKernel ρ ε onCenter p w * S w :=
  rfl

/-- Receptorial integral transform over a compact planar domain `E`, extending `R : E → ℝ` by `0`
outside `E`. -/
noncomputable def receptorIntegralTransform
    (E : Set Euc2) (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (p : Euc2) : ℝ :=
  planarCenterSurroundTransform ρ ε onCenter (extendByZero E R) p

theorem receptorIntegralTransform_def
    (E : Set Euc2) (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (p : Euc2) :
    receptorIntegralTransform E ρ ε onCenter R p =
      planarCenterSurroundTransform ρ ε onCenter (extendByZero E R) p :=
  rfl

@[simp]
theorem receptorIntegralTransform_apply
    (E : Set Euc2) (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (p : Euc2) :
    receptorIntegralTransform E ρ ε onCenter R p =
      ∫ w in Metric.closedBall p ρ,
        centerSurroundKernel ρ ε onCenter p w * extendByZero E R w :=
  rfl

/-- Ganglionic activation field `R̃ : Ẽ → ℝ` induced from the receptorial activation field
`R : E → ℝ` along the retinal-ganglionic isometry `G : E ≃ᵢ Ẽ`. -/
noncomputable def ganglionicActivation
    {E Etilde : Set Euc2} (G : E ≃ᵢ Etilde) (ρ ε : ℝ) (onCenter : Bool)
    (R : E → ℝ) (q : Etilde) : ℝ :=
  receptorIntegralTransform E ρ ε onCenter R (G.symm q)

theorem ganglionicActivation_def
    {E Etilde : Set Euc2} (G : E ≃ᵢ Etilde) (ρ ε : ℝ) (onCenter : Bool)
    (R : E → ℝ) (q : Etilde) :
    ganglionicActivation G ρ ε onCenter R q =
      receptorIntegralTransform E ρ ε onCenter R (G.symm q) :=
  rfl

/-- Evaluation of the ganglionic activation field at `G p = q`, matching `\eqref{gan-rec}`. -/
@[simp]
theorem ganglionicActivation_apply
    {E Etilde : Set Euc2} (G : E ≃ᵢ Etilde) (ρ ε : ℝ) (onCenter : Bool)
    (R : E → ℝ) (p : E) :
    ganglionicActivation G ρ ε onCenter R (G p) =
      ∫ w in Metric.closedBall p.1 ρ,
        centerSurroundKernel ρ ε onCenter p.1 w * extendByZero E R w := by
  simp [ganglionicActivation, receptorIntegralTransform, planarCenterSurroundTransform]

/-- Integrability of the center-surround integrand on every closed receptive disc for any
bounded measurable field. -/
theorem integrableOn_centerSurroundKernel_mul
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {B : ℝ} (hB : ∀ w : Euc2, |S w| ≤ B) (ρ ε : ℝ) (onCenter : Bool) (p : Euc2) :
    IntegrableOn (fun w ↦ centerSurroundKernel ρ ε onCenter p w * S w)
      (Metric.closedBall p ρ) volume := by
  have hmeas : AEStronglyMeasurable (fun w ↦ centerSurroundKernel ρ ε onCenter p w * S w)
      (volume.restrict (Metric.closedBall p ρ)) :=
    ((measurable_centerSurroundKernel ρ ε onCenter p).aestronglyMeasurable.mul hSm).restrict
  have hfin : volume (Metric.closedBall p ρ) < ⊤ :=
    isCompact_closedBall p ρ |>.measure_lt_top
  refine IntegrableOn.of_bound hfin hmeas (max B 0) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_mul]
  calc |centerSurroundKernel ρ ε onCenter p w| * |S w|
      ≤ 1 * max B 0 :=
        mul_le_mul (abs_centerSurroundKernel_le_one ρ ε onCenter p w)
          ((hB w).trans (le_max_left B 0)) (abs_nonneg _) zero_le_one
    _ = max B 0 := one_mul _

/-- Integrability of any bounded measurable field on a closed disc. -/
theorem integrableOn_of_abs_le
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {B : ℝ} (hB : ∀ w : Euc2, |S w| ≤ B) (p : Euc2) (r : ℝ) :
    IntegrableOn S (Metric.closedBall p r) volume := by
  have hfin : volume (Metric.closedBall p r) < ⊤ := (isCompact_closedBall p r).measure_lt_top
  refine IntegrableOn.of_bound hfin hSm.restrict (max B 0) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs]
  exact (hB w).trans (le_max_left B 0)

/-- Two-disc decomposition of `planarCenterSurroundTransform` for `0 ≤ ε`. -/
theorem planarCenterSurroundTransform_eq_two_balls
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {B : ℝ} (hB : ∀ w : Euc2, |S w| ≤ B)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (onCenter : Bool) (p : Euc2) :
    planarCenterSurroundTransform ρ ε onCenter S p =
      (2 * centerSurroundSign onCenter) * (∫ w in Metric.closedBall p (ρ - ε), S w) -
        centerSurroundSign onCenter * (∫ w in Metric.closedBall p ρ, S w) := by
  have hsub : Metric.closedBall p (ρ - ε) ⊆ Metric.closedBall p ρ :=
    Metric.closedBall_subset_closedBall (sub_le_self ρ hε)
  have hint_outer : IntegrableOn S (Metric.closedBall p ρ) volume :=
    integrableOn_of_abs_le hSm hB p ρ
  have hcongr :
      ∫ w in Metric.closedBall p ρ, centerSurroundKernel ρ ε onCenter p w * S w =
        ∫ w in Metric.closedBall p ρ,
          ((2 * centerSurroundSign onCenter) *
              (Metric.closedBall p (ρ - ε)).indicator S w -
            centerSurroundSign onCenter * S w) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun w hw ↦ ?_
    rw [centerSurroundKernel_eq_indicator_sub hε onCenter p w]
    by_cases h1 : w ∈ Metric.closedBall p (ρ - ε)
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      ring
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem hw, Pi.one_apply, mul_zero,
        zero_sub, mul_one]
      ring
  have hint1 : IntegrableOn
      (fun w ↦ (2 * centerSurroundSign onCenter) * (Metric.closedBall p (ρ - ε)).indicator S w)
      (Metric.closedBall p ρ) volume :=
    (hint_outer.indicator measurableSet_closedBall).const_mul (2 * centerSurroundSign onCenter)
  have hint2 : IntegrableOn (fun w ↦ centerSurroundSign onCenter * S w)
      (Metric.closedBall p ρ) volume :=
    hint_outer.const_mul (centerSurroundSign onCenter)
  unfold planarCenterSurroundTransform
  rw [hcongr, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_closedBall, Set.inter_eq_right.mpr hsub]

/-- Real Lebesgue area of a closed planar disc of radius `r ≥ 0` is `π r²`. -/
theorem volume_real_closedBall_eq (p : Euc2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r) = Real.pi * r ^ 2 := by
  simp [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Symmetry of the set-difference area between two equal-radius planar discs:
`μ(U_r(p) \ U_r(q)) = μ(U_r(q) \ U_r(p))`. -/
theorem volume_real_closedBall_diff_eq_symm (p q : Euc2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r \ Metric.closedBall q r) =
      volume.real (Metric.closedBall q r \ Metric.closedBall p r) := by
  have hfin_p : volume (Metric.closedBall p r) ≠ ⊤ :=
    (isCompact_closedBall p r).measure_lt_top.ne
  have hfin_q : volume (Metric.closedBall q r) ≠ ⊤ :=
    (isCompact_closedBall q r).measure_lt_top.ne
  have hfin_inter : volume (Metric.closedBall p r ∩ Metric.closedBall q r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_p (measure_mono inter_subset_left)
  have hfin_diff1 : volume (Metric.closedBall p r \ Metric.closedBall q r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_p (measure_mono sdiff_subset)
  have hfin_diff2 : volume (Metric.closedBall q r \ Metric.closedBall p r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_q (measure_mono sdiff_subset)
  have hdisj1 : Disjoint (Metric.closedBall p r ∩ Metric.closedBall q r)
      (Metric.closedBall p r \ Metric.closedBall q r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hdisj2 : Disjoint (Metric.closedBall q r ∩ Metric.closedBall p r)
      (Metric.closedBall q r \ Metric.closedBall p r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hp :
      volume.real (Metric.closedBall p r) =
        volume.real (Metric.closedBall p r ∩ Metric.closedBall q r) +
          volume.real (Metric.closedBall p r \ Metric.closedBall q r) := by
    have hunion := measureReal_union (μ := volume) hdisj1
      (measurableSet_closedBall.diff measurableSet_closedBall) hfin_inter hfin_diff1
    rwa [inter_union_sdiff] at hunion
  have hq :
      volume.real (Metric.closedBall q r) =
        volume.real (Metric.closedBall p r ∩ Metric.closedBall q r) +
          volume.real (Metric.closedBall q r \ Metric.closedBall p r) := by
    have hfin_inter' : volume (Metric.closedBall q r ∩ Metric.closedBall p r) ≠ ⊤ := by
      rwa [inter_comm]
    have hunion := measureReal_union (μ := volume) hdisj2
      (measurableSet_closedBall.diff measurableSet_closedBall) hfin_inter' hfin_diff2
    rw [inter_union_sdiff, inter_comm] at hunion
    exact hunion
  have heq : volume.real (Metric.closedBall p r) = volume.real (Metric.closedBall q r) := by
    rw [volume_real_closedBall_eq p hr, volume_real_closedBall_eq q hr]
  linarith

/-- Elementary upper bound on the set-difference area of two equal-radius planar discs:
`μ(U_r(p) \ U_r(q)) ≤ 2 π r ‖p - q‖` for all `p, q ∈ ℝ²` and `r ≥ 0`. -/
theorem volume_real_closedBall_diff_le (p q : Euc2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r \ Metric.closedBall q r) ≤
      2 * Real.pi * r * ‖p - q‖ := by
  by_cases hdist : r ≤ ‖p - q‖
  · have hle : volume.real (Metric.closedBall p r \ Metric.closedBall q r) ≤
        volume.real (Metric.closedBall p r) :=
      measureReal_mono sdiff_subset (isCompact_closedBall p r).measure_lt_top.ne
    rw [volume_real_closedBall_eq p hr] at hle
    have hmul : Real.pi * r ^ 2 ≤ 2 * Real.pi * r * ‖p - q‖ := by
      have h1 : Real.pi * r ^ 2 ≤ Real.pi * r * ‖p - q‖ := by
        calc Real.pi * r ^ 2 = (Real.pi * r) * r := by ring
          _ ≤ (Real.pi * r) * ‖p - q‖ :=
            mul_le_mul_of_nonneg_left hdist (mul_nonneg Real.pi_pos.le hr)
      linarith [mul_nonneg (mul_nonneg Real.pi_pos.le hr) (norm_nonneg (p - q))]
    exact hle.trans hmul
  · push Not at hdist
    have hr' : 0 ≤ r - ‖p - q‖ := sub_nonneg.mpr hdist.le
    have hsub1 : Metric.closedBall p (r - ‖p - q‖) ⊆ Metric.closedBall q r := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      calc ‖w - q‖ = ‖(w - p) + (p - q)‖ := by abel_nf
        _ ≤ ‖w - p‖ + ‖p - q‖ := norm_add_le _ _
        _ ≤ (r - ‖p - q‖) + ‖p - q‖ := by linarith
        _ = r := sub_add_cancel _ _
    have hsub2 : Metric.closedBall p r \ Metric.closedBall q r ⊆
        Metric.closedBall p r \ Metric.closedBall p (r - ‖p - q‖) :=
      sdiff_subset_sdiff_right hsub1
    have hfin_p : volume (Metric.closedBall p r) ≠ ⊤ :=
      (isCompact_closedBall p r).measure_lt_top.ne
    have hfin_outer : volume (Metric.closedBall p r \ Metric.closedBall p (r - ‖p - q‖)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_p (measure_mono sdiff_subset)
    have hsub_inner : Metric.closedBall p (r - ‖p - q‖) ⊆ Metric.closedBall p r :=
      Metric.closedBall_subset_closedBall (sub_le_self r (norm_nonneg _))
    have hmono : volume.real (Metric.closedBall p r \ Metric.closedBall q r) ≤
        volume.real (Metric.closedBall p r \ Metric.closedBall p (r - ‖p - q‖)) :=
      measureReal_mono hsub2 hfin_outer
    rw [measureReal_sdiff hsub_inner measurableSet_closedBall (h₁ := hfin_p),
      volume_real_closedBall_eq p hr, volume_real_closedBall_eq p hr'] at hmono
    have halg : Real.pi * r ^ 2 - Real.pi * (r - ‖p - q‖) ^ 2 ≤
        2 * Real.pi * r * ‖p - q‖ := by
      have hid : Real.pi * r ^ 2 - Real.pi * (r - ‖p - q‖) ^ 2 =
          2 * Real.pi * r * ‖p - q‖ - Real.pi * ‖p - q‖ ^ 2 := by ring
      linarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖p - q‖)]
    exact hmono.trans halg

/-- Difference of unweighted disc integrals is bounded by `(M - N) μ(U_r(p) \ U_r(q))`. -/
private theorem abs_setIntegral_closedBall_sub_le
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {N M : ℝ} (hNM : ∀ w : Euc2, N ≤ S w ∧ S w ≤ M)
    {r : ℝ} (hr : 0 ≤ r) (p q : Euc2) :
    |(∫ w in Metric.closedBall p r, S w) - (∫ w in Metric.closedBall q r, S w)| ≤
      (M - N) * volume.real (Metric.closedBall p r \ Metric.closedBall q r) := by
  have hB : ∀ w : Euc2, |S w| ≤ max |N| |M| := by
    intro w
    obtain ⟨h1, h2⟩ := hNM w
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le N, le_max_left |N| |M|],
      h2.trans ((le_abs_self M).trans (le_max_right |N| |M|))⟩
  have hint_p : IntegrableOn S (Metric.closedBall p r) volume := integrableOn_of_abs_le hSm hB p r
  have hint_q : IntegrableOn S (Metric.closedBall q r) volume := integrableOn_of_abs_le hSm hB q r
  set I := Metric.closedBall p r ∩ Metric.closedBall q r
  set A := Metric.closedBall p r \ Metric.closedBall q r
  set Bset := Metric.closedBall q r \ Metric.closedBall p r
  have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_closedBall
  have hB_meas : MeasurableSet Bset := measurableSet_closedBall.diff measurableSet_closedBall
  have hp_split :
      ∫ w in Metric.closedBall p r, S w =
        (∫ w in I, S w) + (∫ w in A, S w) := by
    have hunion : I ∪ A = Metric.closedBall p r := inter_union_sdiff _ _
    have hdisj : Disjoint I A := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hint_I : IntegrableOn S I volume := hint_p.mono_set inter_subset_left
    have hint_A' : IntegrableOn S A volume := hint_p.mono_set sdiff_subset
    rw [← hunion, setIntegral_union hdisj hA_meas hint_I hint_A']
  have hq_split :
      ∫ w in Metric.closedBall q r, S w =
        (∫ w in I, S w) + (∫ w in Bset, S w) := by
    have hunion : I ∪ Bset = Metric.closedBall q r := by
      dsimp [I, Bset]
      rw [inter_comm]
      exact inter_union_sdiff _ _
    have hdisj : Disjoint I Bset := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have hint_I : IntegrableOn S I volume := hint_q.mono_set inter_subset_right
    have hint_B' : IntegrableOn S Bset volume := hint_q.mono_set sdiff_subset
    rw [← hunion, setIntegral_union hdisj hB_meas hint_I hint_B']
  have hdiff_eq :
      (∫ w in Metric.closedBall p r, S w) - (∫ w in Metric.closedBall q r, S w) =
        (∫ w in A, S w) - (∫ w in Bset, S w) := by
    linarith
  have hfin_A : volume A ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall p r).measure_lt_top.ne
    (measure_mono sdiff_subset)
  have hfin_B : volume Bset ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall q r).measure_lt_top.ne
    (measure_mono sdiff_subset)
  have hint_A : IntegrableOn S A volume := hint_p.mono_set sdiff_subset
  have hint_B : IntegrableOn S Bset volume := hint_q.mono_set sdiff_subset
  have hA_lo : N * volume.real A ≤ ∫ w in A, S w := by
    have h := setIntegral_mono_on (integrableOn_const (C := N) (hs := hfin_A)) hint_A hA_meas
      (fun w _ ↦ (hNM w).1)
    simpa [Measure.real, smul_eq_mul, mul_comm] using h
  have hA_hi : ∫ w in A, S w ≤ M * volume.real A := by
    have h := setIntegral_mono_on hint_A (integrableOn_const (C := M) (hs := hfin_A)) hA_meas
      (fun w _ ↦ (hNM w).2)
    simpa [Measure.real, smul_eq_mul, mul_comm] using h
  have hB_lo : N * volume.real Bset ≤ ∫ w in Bset, S w := by
    have h := setIntegral_mono_on (integrableOn_const (C := N) (hs := hfin_B)) hint_B hB_meas
      (fun w _ ↦ (hNM w).1)
    simpa [Measure.real, smul_eq_mul, mul_comm] using h
  have hB_hi : ∫ w in Bset, S w ≤ M * volume.real Bset := by
    have h := setIntegral_mono_on hint_B (integrableOn_const (C := M) (hs := hfin_B)) hB_meas
      (fun w _ ↦ (hNM w).2)
    simpa [Measure.real, smul_eq_mul, mul_comm] using h
  have hvol_eq : volume.real Bset = volume.real A :=
    (volume_real_closedBall_diff_eq_symm p q hr).symm
  rw [hdiff_eq, abs_le]
  constructor
  · have : (N - M) * volume.real A ≤ (∫ w in A, S w) - (∫ w in Bset, S w) := by
      rw [hvol_eq] at hB_hi
      linarith
    linarith [show -(M - N) * volume.real A = (N - M) * volume.real A by ring]
  · rw [hvol_eq] at hB_lo
    linarith

/-- Explicit Lipschitz inequality for `planarCenterSurroundTransform` when `0 ≤ ε ≤ ρ`. -/
theorem abs_planarCenterSurroundTransform_sub_le
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {N M : ℝ} (hNM : ∀ w : Euc2, N ≤ S w ∧ S w ≤ M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) (p q : Euc2) :
    |planarCenterSurroundTransform ρ ε onCenter S p -
        planarCenterSurroundTransform ρ ε onCenter S q| ≤
      (2 * Real.pi * (3 * ρ - 2 * ε) * (M - N)) * ‖p - q‖ := by
  have hB : ∀ w : Euc2, |S w| ≤ max |N| |M| := by
    intro w
    obtain ⟨h1, h2⟩ := hNM w
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le N, le_max_left |N| |M|],
      h2.trans ((le_abs_self M).trans (le_max_right |N| |M|))⟩
  have hMN : 0 ≤ M - N := by
    obtain ⟨h1, h2⟩ := hNM 0
    linarith
  have hρ : 0 ≤ ρ := hε.trans hερ
  have hρε : 0 ≤ ρ - ε := sub_nonneg.mpr hερ
  rw [planarCenterSurroundTransform_eq_two_balls hSm hB hε onCenter p,
    planarCenterSurroundTransform_eq_two_balls hSm hB hε onCenter q]
  set s := centerSurroundSign onCenter
  set I₁ := (∫ w in Metric.closedBall p (ρ - ε), S w) - (∫ w in Metric.closedBall q (ρ - ε), S w)
  set I₂ := (∫ w in Metric.closedBall p ρ, S w) - (∫ w in Metric.closedBall q ρ, S w)
  have halg :
      (2 * s * (∫ w in Metric.closedBall p (ρ - ε), S w) -
          s * (∫ w in Metric.closedBall p ρ, S w)) -
        (2 * s * (∫ w in Metric.closedBall q (ρ - ε), S w) -
          s * (∫ w in Metric.closedBall q ρ, S w)) =
        2 * s * I₁ - s * I₂ := by
    dsimp [I₁, I₂]
    ring
  rw [halg]
  have hs : |s| = 1 := abs_centerSurroundSign onCenter
  have h1 : |I₁| ≤ (M - N) * (2 * Real.pi * (ρ - ε) * ‖p - q‖) :=
    (abs_setIntegral_closedBall_sub_le hSm hNM hρε p q).trans
      (mul_le_mul_of_nonneg_left (volume_real_closedBall_diff_le p q hρε) hMN)
  have h2 : |I₂| ≤ (M - N) * (2 * Real.pi * ρ * ‖p - q‖) :=
    (abs_setIntegral_closedBall_sub_le hSm hNM hρ p q).trans
      (mul_le_mul_of_nonneg_left (volume_real_closedBall_diff_le p q hρ) hMN)
  calc |2 * s * I₁ - s * I₂|
      ≤ |2 * s * I₁| + |s * I₂| := abs_sub _ _
    _ = 2 * |s| * |I₁| + |s| * |I₂| := by simp [abs_mul]
    _ = 2 * |I₁| + |I₂| := by rw [hs]; ring
    _ ≤ 2 * ((M - N) * (2 * Real.pi * (ρ - ε) * ‖p - q‖)) +
          (M - N) * (2 * Real.pi * ρ * ‖p - q‖) := by linarith
    _ = (2 * Real.pi * (3 * ρ - 2 * ε) * (M - N)) * ‖p - q‖ := by ring

/-- `LipschitzWith` formulation of `planarCenterSurroundTransform`. -/
theorem lipschitzWith_planarCenterSurroundTransform
    {S : Euc2 → ℝ} (hSm : AEStronglyMeasurable S volume)
    {N M : ℝ} (hNM : ∀ w : Euc2, N ≤ S w ∧ S w ≤ M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) :
    LipschitzWith (2 * Real.pi * (3 * ρ - 2 * ε) * (M - N)).toNNReal
      (planarCenterSurroundTransform ρ ε onCenter S) := by
  have hMN : 0 ≤ M - N := by obtain ⟨h1, h2⟩ := hNM 0; linarith
  have hL : 0 ≤ 2 * Real.pi * (3 * ρ - 2 * ε) * (M - N) := by
    have : 0 ≤ 3 * ρ - 2 * ε := by linarith
    positivity
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
  exact abs_planarCenterSurroundTransform_sub_le hSm hNM hε hερ onCenter p q

/-- Appendix A Proposition (`\label{app-sec1}`): Lipschitz continuity of the receptorial integral
transform `S = receptorIntegralTransform D ρ ε onCenter R` on a compact domain `D ⊂ ℝ²`. -/
theorem abs_receptorIntegralTransform_sub_le
    {D : Set Euc2} {R : D → ℝ} (hRm : AEStronglyMeasurable (extendByZero D R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) (p q : D) :
    |receptorIntegralTransform D ρ ε onCenter R p.1 -
        receptorIntegralTransform D ρ ε onCenter R q.1| ≤
      (2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)) * dist p q := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact abs_planarCenterSurroundTransform_sub_le hRm (extendByZero_bounds hNM)
    hε hερ onCenter p.1 q.1

/-- `LipschitzWith` formulation of Appendix A Proposition on `D`. -/
theorem lipschitzWith_receptorIntegralTransform
    {D : Set Euc2} {R : D → ℝ} (hRm : AEStronglyMeasurable (extendByZero D R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) :
    LipschitzWith (2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)).toNNReal
      (fun p : D ↦ receptorIntegralTransform D ρ ε onCenter R p.1) := by
  have hL : 0 ≤ 2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0) := by
    have h1 : 0 ≤ 3 * ρ - 2 * ε := by linarith
    have h2 : 0 ≤ max M 0 - min N 0 := by linarith [min_le_right N 0, le_max_right M 0]
    positivity
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq, Real.coe_toNNReal _ hL]
  exact abs_receptorIntegralTransform_sub_le hRm hNM hε hερ onCenter p q

/-- Proposition 3.1 (`\label{lipschitz-prop}`): The hemiretinal ganglionic activation field
`R̃ = ganglionicActivation G ρ ε onCenter R` is Lipschitz continuous on the ganglionic layer `Ẽ`.
-/
theorem abs_ganglionicActivation_sub_le
    {E Etilde : Set Euc2} (G : E ≃ᵢ Etilde)
    {R : E → ℝ} (hRm : AEStronglyMeasurable (extendByZero E R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) (q₁ q₂ : Etilde) :
    |ganglionicActivation G ρ ε onCenter R q₁ -
        ganglionicActivation G ρ ε onCenter R q₂| ≤
      (2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)) * dist q₁ q₂ := by
  have hdist : dist (G.symm q₁) (G.symm q₂) = dist q₁ q₂ := G.symm.dist_eq q₁ q₂
  rw [← hdist]
  exact abs_receptorIntegralTransform_sub_le hRm hNM hε hερ onCenter (G.symm q₁) (G.symm q₂)

/-- `LipschitzWith` formulation of Proposition 3.1 (`\label{lipschitz-prop}`) on `Ẽ`. -/
theorem lipschitzWith_ganglionicActivation
    {E Etilde : Set Euc2} (G : E ≃ᵢ Etilde)
    {R : E → ℝ} (hRm : AEStronglyMeasurable (extendByZero E R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) :
    LipschitzWith (2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)).toNNReal
      (ganglionicActivation G ρ ε onCenter R) := by
  have hL : 0 ≤ 2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0) := by
    have h1 : 0 ≤ 3 * ρ - 2 * ε := by linarith
    have h2 : 0 ≤ max M 0 - min N 0 := by linarith [min_le_right N 0, le_max_right M 0]
    positivity
  rw [lipschitzWith_iff_dist_le_mul]
  intro q₁ q₂
  rw [Real.dist_eq, Real.coe_toNNReal _ hL]
  exact abs_ganglionicActivation_sub_le G hRm hNM hε hερ onCenter q₁ q₂

/-! ### Appendix A Counterexamples and Sharp Formulations -/

/-- Counterexample 1 (Appendix A, Equation (5)): strict inequality
`|S(p) - S(q)| < L ‖p - q‖` for all `p, q ∈ D` fails at `p = q` (`0 < 0` is false for every
`L : ℝ`), even on a compact simply connected disc with a constant receptor field `R ≡ 1`. -/
theorem not_strict_lipschitz_at_diag :
    let D : Set Euc2 := Metric.closedBall 0 1
    let R : D → ℝ := fun _ ↦ 1
    IsCompactSimplyConnected D ∧ IsBoundedBetween R 1 1 ∧
      ¬ ∃ L : ℝ, ∀ p q : D,
        |receptorIntegralTransform D 1 (1 / 2) true R p.1 -
            receptorIntegralTransform D 1 (1 / 2) true R q.1| < L * dist p q := by
  refine ⟨isCompactSimplyConnected_closedBall 0 zero_le_one, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨L, hL⟩
  let p₀ : Metric.closedBall (0 : Euc2) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h0 := hL p₀ p₀
  simp at h0

/-- Sharp repair of `\eqref{eq-lipsch}` for distinct points `p ≠ q`: adding `1` to the Lipschitz
constant yields a strictly positive constant `L > 0` with `|S(p) - S(q)| < L ‖p - q‖` whenever
`p ≠ q`. -/
theorem abs_receptorIntegralTransform_sub_lt_of_ne
    {D : Set Euc2} {R : D → ℝ} (hRm : AEStronglyMeasurable (extendByZero D R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : D, p ≠ q →
      |receptorIntegralTransform D ρ ε onCenter R p.1 -
          receptorIntegralTransform D ρ ε onCenter R q.1| < L * dist p q := by
  let L₀ := 2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)
  have hL₀ : 0 ≤ L₀ := by
    have h1 : 0 ≤ 3 * ρ - 2 * ε := by linarith
    have h2 : 0 ≤ max M 0 - min N 0 := by linarith [min_le_right N 0, le_max_right M 0]
    positivity
  refine ⟨L₀ + 1, by linarith, fun p q hpq ↦ ?_⟩
  have hdist : 0 < dist p q := dist_pos.mpr hpq
  calc |receptorIntegralTransform D ρ ε onCenter R p.1 -
          receptorIntegralTransform D ρ ε onCenter R q.1|
      ≤ L₀ * dist p q := abs_receptorIntegralTransform_sub_le hRm hNM hε hερ onCenter p q
    _ < (L₀ + 1) * dist p q := by nlinarith

/-- Counterexample 2 (Appendix A, Case 1): when `‖p - q‖ > 2 * ρ` with `ρ > 0`,
the discs `U_ρ(p)` and `U_ρ(q)` are disjoint (`U_ρ(p) ∩ U_ρ(q) = ∅`), so `U_ρ(p) \ U_ρ(q)` is
nonempty (equal to `U_ρ(p)`, of area `π ρ² > 0`), rather than `A \ B = B \ A = ∅`. -/
theorem disjoint_closedBalls_diff_nonempty :
    let D : Set Euc2 := Metric.closedBall 0 4
    let ρ : ℝ := 1
    let p : Euc2 := euclideanVec 0 0
    let q : Euc2 := euclideanVec 3 0
    IsCompactSimplyConnected D ∧ p ∈ D ∧ q ∈ D ∧ 0 < ρ ∧ 2 * ρ < ‖p - q‖ ∧
      Disjoint (Metric.closedBall p ρ) (Metric.closedBall q ρ) ∧
      (Metric.closedBall p ρ \ Metric.closedBall q ρ).Nonempty ∧
      volume.real (Metric.closedBall p ρ \ Metric.closedBall q ρ) = Real.pi * ρ ^ 2 := by
  dsimp only
  have hpD : euclideanVec 0 0 ∈ Metric.closedBall (0 : Euc2) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_eq_coord]
    norm_num
  have hqD : euclideanVec 3 0 ∈ Metric.closedBall (0 : Euc2) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_eq_coord]
    norm_num
  have hpq : 2 * (1 : ℝ) < ‖euclideanVec 0 0 - euclideanVec 3 0‖ := by
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), norm_sub_sq_eq_coord]
    norm_num
  have hdisj : Disjoint (Metric.closedBall (euclideanVec 0 0) 1)
      (Metric.closedBall (euclideanVec 3 0) 1) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [mem_closedBall_iff_coord_sq zero_le_one] at hw1 hw2
    simp only [coordX_euclideanVec, coordY_euclideanVec] at hw1 hw2
    nlinarith [sq_nonneg (coordX w - 3 / 2), sq_nonneg (coordY w)]
  have hdiff_eq : Metric.closedBall (euclideanVec 0 0) 1 \
      Metric.closedBall (euclideanVec 3 0) 1 = Metric.closedBall (euclideanVec 0 0) 1 :=
    hdisj.sdiff_eq_left
  refine ⟨isCompactSimplyConnected_closedBall 0 (by norm_num), hpD, hqD, zero_lt_one, hpq,
    hdisj, ?_, ?_⟩
  · rw [hdiff_eq]
    exact ⟨euclideanVec 0 0, Metric.mem_closedBall_self zero_le_one⟩
  · rw [hdiff_eq, volume_real_closedBall_eq _ zero_le_one]

/-- Measure-preserving identification `Euc2 ≃ᵐ ℝ × ℝ` via Cartesian coordinates `(x, y)`. -/
private noncomputable def euc2MeasEquivProd : Euc2 ≃ᵐ ℝ × ℝ where
  toFun := MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp
  invFun := WithLp.toLp 2 ∘ MeasurableEquiv.finTwoArrow.symm
  left_inv p := by
    ext i
    fin_cases i
    all_goals simp [MeasurableEquiv.finTwoArrow]
  right_inv q := by
    ext
    all_goals simp [MeasurableEquiv.finTwoArrow]
  measurable_toFun := MeasurableEquiv.finTwoArrow.measurable.comp
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  measurable_invFun := (PiLp.volume_preserving_toLp (Fin 2)).measurable.comp
    MeasurableEquiv.finTwoArrow.symm.measurable

private theorem volume_preserving_euc2MeasEquivProd :
    MeasurePreserving euc2MeasEquivProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Parabolic shear equivalence `(v, δ) ↦ (-8 + 7 v² / 100 + δ, v)` preserving Lebesgue measure on
`ℝ × ℝ`. -/
private noncomputable def parabolicShearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (-8 + 7 * p.1 ^ 2 / 100 + p.2, p.1)
  invFun q := (q.2, q.1 + 8 - 7 * q.2 ^ 2 / 100)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv q := Prod.ext (by dsimp; ring) rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ measurable_fst
    exact ((measurable_const.add
      ((measurable_const.mul (measurable_fst.pow_const 2)).div_const 100)).add measurable_snd)
  measurable_invFun := by
    refine Measurable.prodMk measurable_snd ?_
    exact ((measurable_fst.add measurable_const).sub
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 100))

private theorem volume_preserving_parabolicShearEquiv :
    MeasurePreserving parabolicShearEquiv volume volume := by
  have hskew : MeasurePreserving
      (fun p : ℝ × ℝ ↦ (p.1, -8 + 7 * p.1 ^ 2 / 100 + p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.skew_product (g := fun x y : ℝ ↦ -8 + 7 * x ^ 2 / 100 + y)
      (MeasurePreserving.id (volume : Measure ℝ))
      ((measurable_const.add
        ((measurable_const.mul (measurable_fst.pow_const 2)).div_const 100)).add measurable_snd)
      (Filter.Eventually.of_forall fun v ↦
        (measurePreserving_add_left (volume : Measure ℝ) _).map_eq)
  have hswap : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, p.1)) volume volume :=
    MeasureTheory.Measure.measurePreserving_swap (μ := volume) (ν := volume)
  change MeasurePreserving (fun p : ℝ × ℝ ↦ (-8 + 7 * p.1 ^ 2 / 100 + p.2, p.1)) volume volume
  exact hswap.comp hskew

private lemma extendByZero_counterexample_eq :
    let D : Set Euc2 := Metric.closedBall 0 12
    let p : Euc2 := euclideanVec 0 0
    let R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
    extendByZero D R = (Metric.closedBall p 8).indicator 1 := by
  dsimp only
  set D : Set Euc2 := Metric.closedBall 0 12
  set p : Euc2 := euclideanVec 0 0
  set R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
  have hp0 : p = 0 := by ext i; fin_cases i <;> simp [p]
  have hinner_sub_D : Metric.closedBall p 8 ⊆ D := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, hp0, dist_zero_right] at hw
    linarith
  ext w
  by_cases hw8 : w ∈ Metric.closedBall p 8
  · rw [extendByZero_of_mem R (hinner_sub_D hw8)]
    simp [R, Set.indicator_of_mem hw8]
  · by_cases hwD : w ∈ D
    · rw [extendByZero_of_mem R hwD]
      simp [R, Set.indicator_of_notMem hw8]
    · rw [extendByZero_of_notMem R hwD, Set.indicator_of_notMem hw8]

private lemma receptorIntegralTransform_counterexample_diff :
    let D : Set Euc2 := Metric.closedBall 0 12
    let p : Euc2 := euclideanVec 0 0
    let q : Euc2 := euclideanVec 2 0
    let R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
    receptorIntegralTransform D 10 2 true R p -
      receptorIntegralTransform D 10 2 true R q =
      2 * volume.real (Metric.closedBall p 8 \ Metric.closedBall q 8) := by
  dsimp only
  set D : Set Euc2 := Metric.closedBall 0 12
  set p : Euc2 := euclideanVec 0 0
  set q : Euc2 := euclideanVec 2 0
  set R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
  have hext_eq : extendByZero D R = (Metric.closedBall p 8).indicator 1 :=
    extendByZero_counterexample_eq
  have h8_sub_p10 : Metric.closedBall p 8 ⊆ Metric.closedBall p 10 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h8_sub_q10 : Metric.closedBall p 8 ⊆ Metric.closedBall q 10 := by
    intro w hw
    rw [mem_closedBall_iff_coord_sq (by norm_num)] at hw ⊢
    simp only [p, q, coordX_euclideanVec, coordY_euclideanVec] at hw ⊢
    nlinarith [sq_nonneg (coordX w), sq_nonneg (coordY w)]
  have hSp : receptorIntegralTransform D 10 2 true R p =
      volume.real (Metric.closedBall p 8) := by
    rw [receptorIntegralTransform_apply, hext_eq]
    have hcongr :
        ∫ w in Metric.closedBall p 10,
            centerSurroundKernel 10 2 true p w * (Metric.closedBall p 8).indicator 1 w =
          ∫ w in Metric.closedBall p 10, (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w := by
      refine setIntegral_congr_fun measurableSet_closedBall fun w _ ↦ ?_
      by_cases hw8 : w ∈ Metric.closedBall p 8
      · have hw_in : w ∈ Metric.closedBall p ((10 : ℝ) - 2) := by
          have : (10 : ℝ) - 2 = 8 := by norm_num
          rwa [this]
        rw [centerSurroundKernel_of_mem_inner hw_in, Set.indicator_of_mem hw8,
          Set.indicator_of_mem hw8]
        simp [centerSurroundSign]
      · rw [Set.indicator_of_notMem hw8, Set.indicator_of_notMem hw8, mul_zero]
    rw [hcongr, setIntegral_indicator measurableSet_closedBall,
      Set.inter_eq_right.mpr h8_sub_p10]
    simp [Measure.real]
  have hSq : receptorIntegralTransform D 10 2 true R q =
      volume.real (Metric.closedBall p 8 ∩ Metric.closedBall q 8) -
        volume.real (Metric.closedBall p 8 \ Metric.closedBall q 8) := by
    rw [receptorIntegralTransform_apply, hext_eq]
    have hcongr :
        ∫ w in Metric.closedBall q 10,
            centerSurroundKernel 10 2 true q w * (Metric.closedBall p 8).indicator 1 w =
          ∫ w in Metric.closedBall q 10,
            ((Metric.closedBall p 8 ∩ Metric.closedBall q 8).indicator (fun _ ↦ (1 : ℝ)) w -
              (Metric.closedBall p 8 \ Metric.closedBall q 8).indicator (fun _ ↦ (1 : ℝ)) w) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun w hw10 ↦ ?_
      have h102 : (10 : ℝ) - 2 = 8 := by norm_num
      by_cases hw8p : w ∈ Metric.closedBall p 8
      · by_cases hw8q : w ∈ Metric.closedBall q 8
        · have hw_in : w ∈ Metric.closedBall q ((10 : ℝ) - 2) := by rwa [h102]
          have hmem : w ∈ Metric.closedBall p 8 ∩ Metric.closedBall q 8 := ⟨hw8p, hw8q⟩
          have hnot : w ∉ Metric.closedBall p 8 \ Metric.closedBall q 8 := fun h ↦ h.2 hw8q
          rw [centerSurroundKernel_of_mem_inner hw_in, Set.indicator_of_mem hw8p,
            Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
          simp [centerSurroundSign]
        · have hw_not_in : w ∉ Metric.closedBall q ((10 : ℝ) - 2) := by rwa [h102]
          have hnot : w ∉ Metric.closedBall p 8 ∩ Metric.closedBall q 8 := fun h ↦ hw8q h.2
          have hmem : w ∈ Metric.closedBall p 8 \ Metric.closedBall q 8 := ⟨hw8p, hw8q⟩
          rw [centerSurroundKernel_of_mem_sdiff hw_not_in hw10, Set.indicator_of_mem hw8p,
            Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]
          simp [centerSurroundSign]
      · have hnot1 : w ∉ Metric.closedBall p 8 ∩ Metric.closedBall q 8 := fun h ↦ hw8p h.1
        have hnot2 : w ∉ Metric.closedBall p 8 \ Metric.closedBall q 8 := fun h ↦ hw8p h.1
        rw [Set.indicator_of_notMem hw8p, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot2]
        ring
    have hmeas_inter : MeasurableSet (Metric.closedBall p 8 ∩ Metric.closedBall q 8) :=
      measurableSet_closedBall.inter measurableSet_closedBall
    have hmeas_diff : MeasurableSet (Metric.closedBall p 8 \ Metric.closedBall q 8) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    have hfin_q10 : volume (Metric.closedBall q 10) < ⊤ :=
      (isCompact_closedBall q 10).measure_lt_top
    rw [hcongr, integral_sub
      ((integrableOn_const (C := (1 : ℝ)) (hs := hfin_q10.ne)).indicator hmeas_inter)
      ((integrableOn_const (C := (1 : ℝ)) (hs := hfin_q10.ne)).indicator hmeas_diff),
      setIntegral_indicator hmeas_inter, setIntegral_indicator hmeas_diff,
      Set.inter_eq_right.mpr (inter_subset_left.trans h8_sub_q10),
      Set.inter_eq_right.mpr (sdiff_subset.trans h8_sub_q10)]
    simp [Measure.real]
  rw [hSp, hSq]
  have hfin8_p : volume (Metric.closedBall p 8) ≠ ⊤ :=
    (isCompact_closedBall p 8).measure_lt_top.ne
  have hfin_inter : volume (Metric.closedBall p 8 ∩ Metric.closedBall q 8) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin8_p (measure_mono inter_subset_left)
  have hfin_diff : volume (Metric.closedBall p 8 \ Metric.closedBall q 8) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin8_p (measure_mono sdiff_subset)
  have hdisj : Disjoint (Metric.closedBall p 8 ∩ Metric.closedBall q 8)
      (Metric.closedBall p 8 \ Metric.closedBall q 8) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit : volume.real (Metric.closedBall p 8) =
      volume.real (Metric.closedBall p 8 ∩ Metric.closedBall q 8) +
        volume.real (Metric.closedBall p 8 \ Metric.closedBall q 8) := by
    have hunion := measureReal_union (μ := volume) hdisj
      (measurableSet_closedBall.diff measurableSet_closedBall) hfin_inter hfin_diff
    rwa [inter_union_sdiff] at hunion
  linarith

private lemma volume_real_closedBall_eight_diff_ge :
    (102 / 5 : ℝ) ≤
      volume.real (Metric.closedBall (euclideanVec 0 0) 8 \
        Metric.closedBall (euclideanVec 2 0) 8) := by
  set p : Euc2 := euclideanVec 0 0
  set q : Euc2 := euclideanVec 2 0
  let box : Set (ℝ × ℝ) := Set.Icc (-6) 6 ×ˢ Set.Icc (1 / 5) (19 / 10)
  let strip : Set Euc2 := euc2MeasEquivProd ⁻¹' (parabolicShearEquiv '' box)
  have hstrip_sub : strip ⊆ Metric.closedBall p 8 \ Metric.closedBall q 8 := by
    intro w hw
    rcases hw with ⟨⟨v, δ⟩, ⟨hv, hδ⟩, hEq⟩
    have hcoord : (coordX w, coordY w) = (-8 + 7 * v ^ 2 / 100 + δ, v) := by
      simpa [euc2MeasEquivProd, parabolicShearEquiv, coordX, coordY] using hEq.symm
    have hx : coordX w = -8 + 7 * v ^ 2 / 100 + δ := congrArg Prod.fst hcoord
    have hy : coordY w = v := congrArg Prod.snd hcoord
    rw [Set.mem_Icc] at hv hδ
    dsimp only at hv hδ
    have hv2 : 0 ≤ v ^ 2 ∧ v ^ 2 ≤ 36 := ⟨sq_nonneg v, by nlinarith⟩
    have hv4 : v ^ 4 ≤ 36 * v ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_iff_coord_sq (by norm_num)]
      simp only [p, coordX_euclideanVec, coordY_euclideanVec, sub_zero, hx, hy]
      have hlo : -39 / 5 + 7 * v ^ 2 / 100 ≤ -8 + 7 * v ^ 2 / 100 + δ := by linarith
      have hhi : -8 + 7 * v ^ 2 / 100 + δ ≤ 0 := by linarith
      have hsq : (-8 + 7 * v ^ 2 / 100 + δ) ^ 2 ≤ (-39 / 5 + 7 * v ^ 2 / 100) ^ 2 := by
        nlinarith
      nlinarith
    · rw [mem_closedBall_iff_coord_sq (by norm_num), not_le]
      simp only [q, coordX_euclideanVec, coordY_euclideanVec, sub_zero, hx, hy]
      have hlin : -8 + 7 * v ^ 2 / 100 + δ - 2 ≤ -81 / 10 + 7 * v ^ 2 / 100 := by linarith
      have hneg : -81 / 10 + 7 * v ^ 2 / 100 ≤ 0 := by linarith
      have hsq : (-81 / 10 + 7 * v ^ 2 / 100) ^ 2 ≤ (-8 + 7 * v ^ 2 / 100 + δ - 2) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (7 * v ^ 2 / 100 - 67 / 70)]
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have himg_eq : parabolicShearEquiv '' box = parabolicShearEquiv.symm ⁻¹' box :=
    parabolicShearEquiv.toEquiv.image_eq_preimage_symm box
  have himg_meas : MeasurableSet (parabolicShearEquiv '' box) := by
    rw [himg_eq]
    exact hbox_meas.preimage parabolicShearEquiv.measurable_invFun
  have hvol_strip : volume.real strip = 102 / 5 := by
    have hmp1 := volume_preserving_euc2MeasEquivProd.measure_preimage himg_meas.nullMeasurableSet
    have hmp2 : volume (parabolicShearEquiv '' box) = volume box := by
      rw [himg_eq]
      exact volume_preserving_parabolicShearEquiv.symm.measure_preimage
        hbox_meas.nullMeasurableSet
    have hbox_vol : volume.real box = 102 / 5 := by
      simp only [box, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 - (-6)),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 19 / 10 - 1 / 5)]
      norm_num
    simpa [Measure.real, strip, hmp1, hmp2] using hbox_vol
  have hfin8 : volume (Metric.closedBall p 8 \ Metric.closedBall q 8) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall p 8).measure_lt_top.ne (measure_mono sdiff_subset)
  calc (102 / 5 : ℝ) = volume.real strip := hvol_strip.symm
    _ ≤ volume.real (Metric.closedBall p 8 \ Metric.closedBall q 8) :=
      measureReal_mono hstrip_sub hfin8

private lemma volume_real_closedBall_ten_diff_le :
    volume.real (Metric.closedBall (euclideanVec 0 0) 10 \
      Metric.closedBall (euclideanVec 2 0) 10) ≤ 40 := by
  set p : Euc2 := euclideanVec 0 0
  set q : Euc2 := euclideanVec 2 0
  let diff10 : Set Euc2 := Metric.closedBall p 10 \ Metric.closedBall q 10
  let prod10 : Set (ℝ × ℝ) := euc2MeasEquivProd.symm ⁻¹' diff10
  have hdiff10_meas : MeasurableSet diff10 :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hprod10_meas : MeasurableSet prod10 :=
    hdiff10_meas.preimage euc2MeasEquivProd.symm.measurable
  have hvol_eq : volume diff10 = volume prod10 := by
    have h := volume_preserving_euc2MeasEquivProd.symm.measure_preimage
      hdiff10_meas.nullMeasurableSet
    exact h.symm
  have hslice_v : ∀ v : ℝ, volume {u : ℝ | (u, v) ∈ prod10} ≤
      (Set.Icc (-10 : ℝ) 10).indicator (fun _ ↦ ENNReal.ofReal 2) v := by
    intro v
    by_cases hv : v ∈ Set.Icc (-10 : ℝ) 10
    · rw [Set.indicator_of_mem hv]
      rw [Set.mem_Icc] at hv
      have hv2 : v ^ 2 ≤ 100 := by nlinarith
      let a := Real.sqrt (100 - v ^ 2)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = 100 - v ^ 2 := Real.sq_sqrt (by linarith)
      have hsub : {u : ℝ | (u, v) ∈ prod10} ⊆ Set.Icc (-a) (2 - a) := by
        intro u hu
        have hw : euclideanVec u v ∈ diff10 := by
          have heq : euc2MeasEquivProd.symm (u, v) = euclideanVec u v := by
            ext i
            fin_cases i
            all_goals simp [euc2MeasEquivProd, euclideanVec, MeasurableEquiv.finTwoArrow]
          simpa [prod10, heq] using hu
        obtain ⟨hw1, hw2⟩ := hw
        rw [mem_closedBall_iff_coord_sq (by norm_num)] at hw1 hw2
        simp only [p, q, coordX_euclideanVec, coordY_euclideanVec, sub_zero] at hw1 hw2
        rw [not_le] at hw2
        rw [Set.mem_Icc]
        have hu_le : u ≤ a := by nlinarith
        have hu_ge : -a ≤ u := by nlinarith
        have hu2_gt : 2 - a > u ∨ u > 2 + a := by
          have : (u - 2) ^ 2 > a ^ 2 := by linarith
          rcases lt_trichotomy (u - 2) 0 with hneg | hzero | hpos
          · left; nlinarith
          · exfalso; rw [hzero] at this; nlinarith
          · right; nlinarith
        rcases hu2_gt with hlt | hgt
        · exact ⟨hu_ge, hlt.le⟩
        · exfalso; linarith
      calc volume {u : ℝ | (u, v) ∈ prod10}
          ≤ volume (Set.Icc (-a) (2 - a)) := measure_mono hsub
        _ = ENNReal.ofReal ((2 - a) - (-a)) := Real.volume_Icc
        _ = ENNReal.ofReal 2 := by ring_nf
    · have hemp : {u : ℝ | (u, v) ∈ prod10} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hu
        apply hv
        have hw : euclideanVec u v ∈ diff10 := by
          have heq : euc2MeasEquivProd.symm (u, v) = euclideanVec u v := by
            ext i
            fin_cases i
            all_goals simp [euc2MeasEquivProd, euclideanVec, MeasurableEquiv.finTwoArrow]
          simpa [prod10, heq] using hu
        have hw1 := hw.1
        rw [mem_closedBall_iff_coord_sq (by norm_num)] at hw1
        simp only [p, coordX_euclideanVec, coordY_euclideanVec, sub_zero] at hw1
        rw [Set.mem_Icc]
        constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
      simp [hemp]
  have hprod_le : volume prod10 ≤ ENNReal.ofReal 40 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hprod10_meas]
    calc ∫⁻ v : ℝ, volume {u : ℝ | (u, v) ∈ prod10}
        ≤ ∫⁻ v : ℝ, (Set.Icc (-10 : ℝ) 10).indicator (fun _ ↦ ENNReal.ofReal 2) v :=
          lintegral_mono hslice_v
      _ = ENNReal.ofReal 2 * volume (Set.Icc (-10 : ℝ) 10) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, mul_comm]
      _ = ENNReal.ofReal 40 := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  rw [Measure.real, hvol_eq]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
  simpa using htoReal

/-- Counterexample 3 (Appendix A): omitting the center-surround
kernel `K` inside the integral and claiming `|S(p) - S(q)| ≤ (M - N) μ(U_ρ(p) \ U_ρ(q))` fails
when `0 < ε < ρ`. Taking `D = U_{12}(0)`, `ρ = 10`, `ε = 2`, `p = (0, 0)`, `q = (2, 0)`, and
`S = 1_{U_8(p)}` (so `0 ≤ S ≤ 1`), we have `|S(p) - S(q)| > (1 - 0) μ(U_{10}(p) \ U_{10}(q))`. -/
theorem not_bound_by_outer_diff_volume :
    let D : Set Euc2 := Metric.closedBall 0 12
    let p : Euc2 := euclideanVec 0 0
    let q : Euc2 := euclideanVec 2 0
    let R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
    IsCompactSimplyConnected D ∧ p ∈ D ∧ q ∈ D ∧
      IsBoundedBetween R 0 1 ∧
      AEStronglyMeasurable (extendByZero D R) volume ∧
      ¬ (|receptorIntegralTransform D 10 2 true R p -
            receptorIntegralTransform D 10 2 true R q| ≤
          (1 - 0) * volume.real (Metric.closedBall p 10 \ Metric.closedBall q 10)) := by
  dsimp only
  set D : Set Euc2 := Metric.closedBall 0 12
  set p : Euc2 := euclideanVec 0 0
  set q : Euc2 := euclideanVec 2 0
  set R : D → ℝ := fun w ↦ (Metric.closedBall p 8).indicator (fun _ ↦ (1 : ℝ)) w.1
  have hp0 : p = 0 := by ext i; fin_cases i <;> simp [p]
  have hpD : p ∈ D := by
    rw [hp0]
    exact Metric.mem_closedBall_self (by norm_num)
  have hqD : q ∈ D := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_eq_coord]
    simp only [q, coordX_euclideanVec, coordY_euclideanVec]
    norm_num
  have hR_bounds : IsBoundedBetween R 0 1 := by
    intro w
    dsimp [R]
    by_cases hw8 : w.1 ∈ Metric.closedBall p 8
    · simp [Set.indicator_of_mem hw8]
    · simp [Set.indicator_of_notMem hw8]
  have hRm : AEStronglyMeasurable (extendByZero D R) volume := by
    rw [extendByZero_counterexample_eq]
    exact (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable
  have hdiff_val := receptorIntegralTransform_counterexample_diff
  have hlower := volume_real_closedBall_eight_diff_ge
  have hupper := volume_real_closedBall_ten_diff_le
  refine ⟨isCompactSimplyConnected_closedBall 0 (by norm_num), hpD, hqD, hR_bounds, hRm, ?_⟩
  rw [hdiff_val, abs_of_nonneg (by positivity)]
  linarith

end Papers.arxiv_2202_07432.PrecorticalVision
