module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisha Dayag, Kevin Bui, Fredrick Park,
   Jack Xin, "An Image Segmentation Model with Transformed Total Variation", arXiv:2406.00571
   (v1), https://arxiv.org/abs/2406.00571v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

/-!
# Transformed $\ell_1$ Penalty and Continuous Segmentation Background

Formalizes the Section 1 continuous image segmentation background (valued in `ℝ≥0∞` so
infinite-length contours and non-integrable energies evaluate to `⊤`, with guarded `.toReal`
bridges to Bochner integrals) and the scalar and finite-indexed transformed $\ell_1$ (TL1) penalty
functions from Elisha Dayag, Kevin Bui, Fredrick Park, and Jack Xin, *An Image Segmentation Model
with Transformed Total Variation*, `arXiv:2406.00571v1` (`https://arxiv.org/abs/2406.00571v1`).

## Main declarations

- **Continuous segmentation background**:
  - `mumfordShahFunctional`, `mumfordShahFunctional_def`, `mumfordShahFunctional_toReal`
  - `IsFuzzyMembership`, `isFuzzyMembership_def`, `isFuzzyMembership_iff`,
    `isFuzzyMembership_iff_mem_stdSimplex`, `isFuzzyMembership_nonneg`,
    `isFuzzyMembership_le_one`, `isFuzzyMembership_const`
  - `continuousFuzzyRegionFunctional`, `continuousFuzzyRegionFunctional_def`,
    `continuousFuzzyRegionFunctional_toReal`
- **Scalar transformed $\ell_1$ penalty**:
  - `tl1Penalty`, `tl1Penalty_def`, `tl1Penalty_zero`, `tl1Penalty_neg`, `tl1Penalty_abs`,
    `tl1Penalty_nonneg`, `tl1Penalty_pos_iff`, `tl1Penalty_eq_zero_iff`,
    `tl1Penalty_lt_add_one`, `tl1Penalty_le_add_one`, `tl1Penalty_strictMonoOn`,
    `tl1Penalty_mono_abs`, `tl1Penalty_subadd_nonneg`, `tl1Penalty_triangle`,
    `abs_tl1Penalty_sub_le`, `tl1Penalty_le_mul_abs`,
    `abs_le_tl1Penalty_of_abs_le_one`, `tl1Penalty_le_abs_of_one_le_abs`,
    `continuous_tl1Penalty`, `tendsto_tl1Penalty_atTop`,
    `tendsto_tl1Penalty_nhdsWithin_zero`
- **Finite-indexed transformed $\ell_1$ penalty**:
  - `tl1Norm`, `tl1Norm_def`, `tl1Norm_zero`, `tl1Norm_neg`, `tl1Norm_nonneg`,
    `tl1Norm_eq_zero_iff`, `tl1Norm_triangle`, `abs_tl1Norm_sub_le`,
    `tl1Norm_le_card_mul_add_one`, `tl1Norm_le_mul_sum_abs`, `continuous_tl1Norm`,
    `tendsto_tl1Norm_atTop`, `tendsto_tl1Norm_nhdsWithin_zero`

## Source correspondence

- `conference_101719.tex`, Section 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00571

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

section ContinuousBackground

/-- Extended-nonnegative-real continuous Mumford--Shah image segmentation functional on an open
planar domain `Ω` for observed image `f`, piecewise-smooth reconstruction `u`, contour set `C`,
fidelity weight `lam`, and contour-length weight `μ`. Valued in `ℝ≥0∞` so infinite-length contours
`μH[1] C = ⊤` or non-integrable functions evaluate to `⊤`. -/
noncomputable def mumfordShahFunctional
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin 2)))
    (lam μ : ℝ≥0∞) : ℝ≥0∞ :=
  lam * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2)) + μ * μH[1] C +
    ∫⁻ x in (Ω : Set _) \ C, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2)

/-- Unfolding identity for `mumfordShahFunctional`. -/
theorem mumfordShahFunctional_def
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin 2)))
    (lam μ : ℝ≥0∞) :
    mumfordShahFunctional Ω f u C lam μ =
      lam * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2)) + μ * μH[1] C +
        ∫⁻ x in (Ω : Set _) \ C, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) := rfl

/-- Guarded real-valued Bochner-integral bridge for `mumfordShahFunctional` when `0 ≤ lam`,
`0 ≤ μ`, `μH[1] C ≠ ⊤`, `(f - u)^2` is integrable on `Ω`, and `‖fderiv ℝ u‖^2` is integrable on
`Ω \ C`. -/
theorem mumfordShahFunctional_toReal
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hC : μH[1] C ≠ ⊤)
    (hfid : IntegrableOn (fun x ↦ (f x - u x) ^ 2) Ω)
    (hgrad : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) ((Ω : Set _) \ C)) :
    (mumfordShahFunctional Ω f u C (ENNReal.ofReal lam) (ENNReal.ofReal μ)).toReal =
      lam * (∫ x in Ω, (f x - u x) ^ 2) + μ * (μH[1] C).toReal +
        ∫ x in (Ω : Set _) \ C, ‖fderiv ℝ u x‖ ^ 2 := by
  rw [mumfordShahFunctional_def]
  have hI1_eq : ∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) =
      ENNReal.ofReal (∫ x in Ω, (f x - u x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hfid (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hI2_eq : ∫⁻ x in (Ω : Set _) \ C, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) =
      ENNReal.ofReal (∫ x in (Ω : Set _) \ C, ‖fderiv ℝ u x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hgrad (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hI1_eq, hI2_eq]
  have h1_ne : ENNReal.ofReal lam * ENNReal.ofReal (∫ x in Ω, (f x - u x) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h2_ne : ENNReal.ofReal μ * μH[1] C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  have h3_ne : ENNReal.ofReal (∫ x in (Ω : Set _) \ C, ‖fderiv ℝ u x‖ ^ 2) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩) h3_ne,
    ENNReal.toReal_add h1_ne h2_ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hlam, ENNReal.toReal_ofReal hμ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Predicate stating that `U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ` is an `N`-phase fuzzy
membership function on `Ω`: at every point `x ∈ Ω`, the weights `U i x` lie in `[0, 1]` and sum
to `1`. -/
def IsFuzzyMembership {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x ∈ Ω, (∑ i, U i x = 1) ∧ ∀ i, 0 ≤ U i x ∧ U i x ≤ 1

/-- Unfolding equivalence for `IsFuzzyMembership`. -/
theorem isFuzzyMembership_def {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFuzzyMembership Ω U ↔
      ∀ x ∈ Ω, (∑ i, U i x = 1) ∧ ∀ i, 0 ≤ U i x ∧ U i x ≤ 1 := Iff.rfl

/-- Characterization of `IsFuzzyMembership` as pointwise simplex membership on `Ω`. -/
@[simp, grind =]
theorem isFuzzyMembership_iff {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFuzzyMembership Ω U ↔
      ∀ x ∈ Ω, (∑ i, U i x = 1) ∧ ∀ i, 0 ≤ U i x ∧ U i x ≤ 1 := Iff.rfl

/-- Equivalence between `IsFuzzyMembership Ω U` and pointwise membership in the canonical
probability simplex `Optimization.stdSimplex (Fin N)`. -/
theorem isFuzzyMembership_iff_mem_stdSimplex {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsFuzzyMembership Ω U ↔
      ∀ x ∈ Ω, WithLp.toLp 2 (fun i ↦ U i x) ∈ Optimization.stdSimplex (Fin N) := by
  rw [isFuzzyMembership_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Optimization.mem_stdSimplex_iff]
  constructor
  · rintro ⟨hsum, hbounds⟩
    exact ⟨fun i ↦ (hbounds i).1, hsum⟩
  · rintro ⟨hnn, hsum⟩
    refine ⟨hsum, fun i ↦ ⟨hnn i, ?_⟩⟩
    calc U i x ≤ ∑ j : Fin N, U j x :=
          Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
      _ = 1 := hsum

/-- Each phase of a fuzzy membership function is nonnegative on `Ω`. -/
theorem isFuzzyMembership_nonneg {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsFuzzyMembership Ω U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (i : Fin N) :
    0 ≤ U i x :=
  ((hU x hx).2 i).1

/-- Each phase of a fuzzy membership function is bounded above by `1` on `Ω`. -/
theorem isFuzzyMembership_le_one {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsFuzzyMembership Ω U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (i : Fin N) :
    U i x ≤ 1 :=
  ((hU x hx).2 i).2

/-- For `0 < N`, the uniform constant partition `1 / N` defines a valid `N`-phase fuzzy membership
function on any open set `Ω`. -/
theorem isFuzzyMembership_const {N : ℕ} (hN : 0 < N)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    IsFuzzyMembership Ω (fun (_ : Fin N) (_ : EuclideanSpace ℝ (Fin 2)) ↦ (1 : ℝ) / N) := by
  intro _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, fun _ ↦ ⟨by positivity, div_le_self zero_le_one (Nat.one_le_cast.mpr hN)⟩⟩
  simp [Finset.sum_const, mul_inv_cancel₀ hN_pos.ne']

/-- Extended-nonnegative-real continuous `N`-phase fuzzy region segmentation functional with data
fidelity term and total variation regularization weighted by `lam`. Valued in `ℝ≥0∞` so
non-integrable candidates evaluate to `⊤`. -/
noncomputable def continuousFuzzyRegionFunctional {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℝ≥0∞)
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin N → ℝ) : ℝ≥0∞ :=
  ∑ i, ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * U i x)) +
    lam * ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ (U i) x‖)

/-- Unfolding identity for `continuousFuzzyRegionFunctional`. -/
theorem continuousFuzzyRegionFunctional_def {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℝ≥0∞)
    (U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : Fin N → ℝ) :
    continuousFuzzyRegionFunctional Ω f lam U c =
      ∑ i, ((∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * U i x)) +
        lam * ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ (U i) x‖) := rfl

/-- Guarded real-valued Bochner-integral bridge for `continuousFuzzyRegionFunctional` when
`0 ≤ lam`, `IsFuzzyMembership Ω U`, and each phase's fidelity and gradient-norm terms are
integrable on `Ω`. -/
theorem continuousFuzzyRegionFunctional_toReal {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {lam : ℝ}
    {U : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {c : Fin N → ℝ}
    (hlam : 0 ≤ lam) (hU : IsFuzzyMembership Ω U)
    (hfid : ∀ i, IntegrableOn (fun x ↦ (f x - c i) ^ 2 * U i x) Ω)
    (hgrad : ∀ i, IntegrableOn (fun x ↦ ‖fderiv ℝ (U i) x‖) Ω) :
    (continuousFuzzyRegionFunctional Ω f (ENNReal.ofReal lam) U c).toReal =
      ∑ i, ((∫ x in Ω, (f x - c i) ^ 2 * U i x) + lam * ∫ x in Ω, ‖fderiv ℝ (U i) x‖) := by
  rw [continuousFuzzyRegionFunctional_def]
  have hterm_eq : ∀ i : Fin N,
      (∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * U i x)) +
          ENNReal.ofReal lam * ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ (U i) x‖ =
        ENNReal.ofReal
          ((∫ x in Ω, (f x - c i) ^ 2 * U i x) + lam * ∫ x in Ω, ‖fderiv ℝ (U i) x‖) := by
    intro i
    have hnn_fid : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (f x - c i) ^ 2 * U i x := by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact ae_of_all _ fun x hx ↦ mul_nonneg (sq_nonneg _) (isFuzzyMembership_nonneg hU hx i)
    have h1 : ∫⁻ x in Ω, ENNReal.ofReal ((f x - c i) ^ 2 * U i x) =
        ENNReal.ofReal (∫ x in Ω, (f x - c i) ^ 2 * U i x) :=
      (ofReal_integral_eq_lintegral_ofReal (hfid i) hnn_fid).symm
    have h2 : ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ (U i) x‖ =
        ENNReal.ofReal (∫ x in Ω, ‖fderiv ℝ (U i) x‖) :=
      (ofReal_integral_eq_lintegral_ofReal (hgrad i) (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    have h1_nn : 0 ≤ ∫ x in Ω, (f x - c i) ^ 2 * U i x :=
      setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
        mul_nonneg (sq_nonneg _) (isFuzzyMembership_nonneg hU hx i)
    have h2_nn : 0 ≤ ∫ x in Ω, ‖fderiv ℝ (U i) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [h1, h2, ← ENNReal.ofReal_mul hlam,
      ← ENNReal.ofReal_add h1_nn (mul_nonneg hlam h2_nn)]
  simp_rw [hterm_eq]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal ?_
  exact add_nonneg
    (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      mul_nonneg (sq_nonneg _) (isFuzzyMembership_nonneg hU hx i))
    (mul_nonneg hlam (integral_nonneg fun _ ↦ norm_nonneg _))

end ContinuousBackground

section ScalarTL1

/-- The scalar transformed $\ell_1$ (TL1) penalty with shape parameter `a` evaluated at `t`:
`(a + 1) * |t| / (a + |t|)`. -/
noncomputable def tl1Penalty (a t : ℝ) : ℝ := (a + 1) * |t| / (a + |t|)

/-- Unfolding identity for `tl1Penalty`. -/
theorem tl1Penalty_def (a t : ℝ) : tl1Penalty a t = (a + 1) * |t| / (a + |t|) := rfl

/-- Evaluation of `tl1Penalty` at `0`. -/
@[simp, grind =]
theorem tl1Penalty_zero (a : ℝ) : tl1Penalty a 0 = 0 := by
  simp [tl1Penalty_def]

/-- Evenness of `tl1Penalty` in its scalar argument. -/
@[simp, grind =]
theorem tl1Penalty_neg (a t : ℝ) : tl1Penalty a (-t) = tl1Penalty a t := by
  simp [tl1Penalty_def]

/-- Invariance of `tl1Penalty` under taking absolute value. -/
@[simp, grind =]
theorem tl1Penalty_abs (a t : ℝ) : tl1Penalty a |t| = tl1Penalty a t := by
  simp [tl1Penalty_def]

/-- Nonnegativity of `tl1Penalty` for `0 ≤ a`. -/
theorem tl1Penalty_nonneg {a t : ℝ} (ha : 0 ≤ a) : 0 ≤ tl1Penalty a t := by
  rw [tl1Penalty_def]
  positivity

/-- Positivity characterization of `tl1Penalty` for `0 < a`. -/
theorem tl1Penalty_pos_iff {a t : ℝ} (ha : 0 < a) : 0 < tl1Penalty a t ↔ t ≠ 0 := by
  rw [tl1Penalty_def, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by linarith), abs_pos]

/-- Zero-locus characterization of `tl1Penalty` for `0 < a`. -/
theorem tl1Penalty_eq_zero_iff {a t : ℝ} (ha : 0 < a) : tl1Penalty a t = 0 ↔ t = 0 := by
  rw [tl1Penalty_def, div_eq_zero_iff, mul_eq_zero]
  have h1 : a + 1 ≠ 0 := by linarith
  have h2 : a + |t| ≠ 0 := by positivity
  simp [h1, h2]

/-- Strict upper bound `tl1Penalty a t < a + 1` for `0 < a`. -/
theorem tl1Penalty_lt_add_one {a t : ℝ} (ha : 0 < a) : tl1Penalty a t < a + 1 := by
  rw [tl1Penalty_def, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left |t| ha) (by linarith)

/-- Upper bound `tl1Penalty a t ≤ a + 1` for `0 < a`. -/
theorem tl1Penalty_le_add_one {a t : ℝ} (ha : 0 < a) : tl1Penalty a t ≤ a + 1 :=
  le_of_lt (tl1Penalty_lt_add_one ha)

/-- Strict monotonicity of `tl1Penalty a` on `[0, ∞)` for `0 < a`. -/
theorem tl1Penalty_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (tl1Penalty a) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [tl1Penalty_def, tl1Penalty_def, abs_of_nonneg hx, abs_of_nonneg hy,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < (a + 1) * a * (y - x) :=
    mul_pos (mul_pos (by linarith) ha) (sub_pos.mpr hxy)
  linarith

/-- Monotonicity of `tl1Penalty a` with respect to absolute value for `0 < a`. -/
theorem tl1Penalty_mono_abs {a s t : ℝ} (ha : 0 < a) (hst : |s| ≤ |t|) :
    tl1Penalty a s ≤ tl1Penalty a t := by
  simpa using (tl1Penalty_strictMonoOn ha).monotoneOn (abs_nonneg s) (abs_nonneg t) hst

/-- Subadditivity of `tl1Penalty a` on nonnegative reals for `0 < a`. -/
theorem tl1Penalty_subadd_nonneg {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tl1Penalty a (x + y) ≤ tl1Penalty a x + tl1Penalty a y := by
  rw [tl1Penalty_def, tl1Penalty_def, tl1Penalty_def, abs_of_nonneg (add_nonneg hx hy),
    abs_of_nonneg hx, abs_of_nonneg hy]
  have h1 : (a + 1) * x / (a + (x + y)) ≤ (a + 1) * x / (a + x) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (a + 1) * y / (a + (x + y)) ≤ (a + 1) * y / (a + y) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc
    (a + 1) * (x + y) / (a + (x + y))
      = (a + 1) * x / (a + (x + y)) + (a + 1) * y / (a + (x + y)) := by ring
    _ ≤ (a + 1) * x / (a + x) + (a + 1) * y / (a + y) := add_le_add h1 h2

/-- Triangle inequality for `tl1Penalty a` when `0 < a`. -/
theorem tl1Penalty_triangle {a s t : ℝ} (ha : 0 < a) :
    tl1Penalty a (s + t) ≤ tl1Penalty a s + tl1Penalty a t := by
  calc
    tl1Penalty a (s + t)
      ≤ tl1Penalty a (|s| + |t|) := by
        refine tl1Penalty_mono_abs ha ?_
        rw [abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t))]
        exact abs_add_le s t
    _ ≤ tl1Penalty a |s| + tl1Penalty a |t| :=
        tl1Penalty_subadd_nonneg ha (abs_nonneg s) (abs_nonneg t)
    _ = tl1Penalty a s + tl1Penalty a t := by simp

/-- Reverse triangle inequality for `tl1Penalty a` when `0 < a`. -/
theorem abs_tl1Penalty_sub_le {a s t : ℝ} (ha : 0 < a) :
    |tl1Penalty a s - tl1Penalty a t| ≤ tl1Penalty a (s - t) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := tl1Penalty_triangle ha (s := s - t) (t := t)
    rw [sub_add_cancel] at h
    linarith
  · have h := tl1Penalty_triangle ha (s := t - s) (t := s)
    rw [sub_add_cancel, ← neg_sub s t, tl1Penalty_neg] at h
    linarith

/-- Linear upper bound on `tl1Penalty a t` by `(a + 1) / a * |t|` for `0 < a`. -/
theorem tl1Penalty_le_mul_abs {a t : ℝ} (ha : 0 < a) :
    tl1Penalty a t ≤ (a + 1) / a * |t| := by
  rw [tl1Penalty_def, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_left (by positivity) ha (le_add_of_nonneg_right (abs_nonneg t))

/-- Lower comparison `|t| ≤ tl1Penalty a t` on `|t| ≤ 1` for `0 < a`. -/
theorem abs_le_tl1Penalty_of_abs_le_one {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1) :
    |t| ≤ tl1Penalty a t := by
  rw [tl1Penalty_def, le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg t]

/-- Upper comparison `tl1Penalty a t ≤ |t|` on `1 ≤ |t|` for `0 < a`. -/
theorem tl1Penalty_le_abs_of_one_le_abs {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ |t|) :
    tl1Penalty a t ≤ |t| := by
  rw [tl1Penalty_def, div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg t]

/-- Continuity of `tl1Penalty a` for `0 < a`. -/
theorem continuous_tl1Penalty {a : ℝ} (ha : 0 < a) : Continuous (tl1Penalty a) := by
  unfold tl1Penalty
  refine Continuous.div (continuous_const.mul continuous_abs)
    (continuous_const.add continuous_abs) fun t ↦ ne_of_gt (by positivity)

/-- As `a → ∞`, `tl1Penalty a t` converges pointwise to `|t|`. -/
theorem tendsto_tl1Penalty_atTop (t : ℝ) :
    Tendsto (fun a ↦ tl1Penalty a t) atTop (𝓝 |t|) := by
  have hlim : Tendsto (fun a : ℝ ↦ (1 + 1 / a) * |t| / (1 + |t| / a)) atTop
      (𝓝 ((1 + 0) * |t| / (1 + 0))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).mul
        tendsto_const_nhds)
    · exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hlim' : Tendsto (fun a : ℝ ↦ (1 + 1 / a) * |t| / (1 + |t| / a)) atTop (𝓝 |t|) := by
    simpa using hlim
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [tl1Penalty_def]
  field_simp

/-- As `a → 0⁺`, `tl1Penalty a t` converges pointwise to the $\ell_0$ indicator
`if t = 0 then 0 else 1`. -/
theorem tendsto_tl1Penalty_nhdsWithin_zero (t : ℝ) :
    Tendsto (fun a ↦ tl1Penalty a t) (𝓝[>] 0) (𝓝 (if t = 0 then 0 else 1)) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [ite_eq_right ht]
    have hlim : Tendsto (fun a : ℝ ↦ (a + 1) * |t| / (a + |t|)) (𝓝 0)
        (𝓝 ((0 + 1) * |t| / (0 + |t|))) := by
      refine Tendsto.div ?_ ?_ (by simpa using ht)
      · exact (continuous_id.add continuous_const).continuousAt.tendsto.mul tendsto_const_nhds
      · exact (continuous_id.add continuous_const).continuousAt.tendsto
    have hval : (0 + 1) * |t| / (0 + |t|) = 1 := by
      rw [zero_add, zero_add, one_mul, div_self (abs_ne_zero.mpr ht)]
    rw [hval] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

end ScalarTL1

section VectorTL1

/-- The finite-indexed transformed $\ell_1$ (TL1) penalty `∑ i, tl1Penalty a (x i)`. -/
noncomputable def tl1Norm {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, tl1Penalty a (x i)

/-- Unfolding identity for `tl1Norm`. -/
theorem tl1Norm_def {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) :
    tl1Norm a x = ∑ i, tl1Penalty a (x i) := rfl

/-- Evaluation of `tl1Norm` at `0`. -/
@[simp, grind =]
theorem tl1Norm_zero {ι : Type*} [Fintype ι] (a : ℝ) :
    tl1Norm a (0 : ι → ℝ) = 0 := by
  simp [tl1Norm_def]

/-- Evenness of `tl1Norm` under negation. -/
@[simp, grind =]
theorem tl1Norm_neg {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) :
    tl1Norm a (-x) = tl1Norm a x := by
  simp [tl1Norm_def]

/-- Nonnegativity of `tl1Norm` for `0 ≤ a`. -/
theorem tl1Norm_nonneg {ι : Type*} [Fintype ι] {a : ℝ} {x : ι → ℝ} (ha : 0 ≤ a) :
    0 ≤ tl1Norm a x :=
  Finset.sum_nonneg fun _ _ ↦ tl1Penalty_nonneg ha

/-- Definiteness of `tl1Norm`: for `0 < a`, `tl1Norm a x = 0 ↔ x = 0`. -/
theorem tl1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {a : ℝ} {x : ι → ℝ} (ha : 0 < a) :
    tl1Norm a x = 0 ↔ x = 0 := by
  rw [tl1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ tl1Penalty_nonneg ha.le)]
  simp [tl1Penalty_eq_zero_iff ha, funext_iff]

/-- Triangle inequality for `tl1Norm a` when `0 < a`. -/
theorem tl1Norm_triangle {ι : Type*} [Fintype ι] {a : ℝ} {x y : ι → ℝ} (ha : 0 < a) :
    tl1Norm a (x + y) ≤ tl1Norm a x + tl1Norm a y := by
  rw [tl1Norm_def, tl1Norm_def, tl1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ tl1Penalty_triangle ha

/-- Reverse triangle inequality for `tl1Norm a` when `0 < a`. -/
theorem abs_tl1Norm_sub_le {ι : Type*} [Fintype ι] {a : ℝ} {x y : ι → ℝ} (ha : 0 < a) :
    |tl1Norm a x - tl1Norm a y| ≤ tl1Norm a (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := tl1Norm_triangle ha (x := x - y) (y := y)
    rw [sub_add_cancel] at h
    linarith
  · have h := tl1Norm_triangle ha (x := y - x) (y := x)
    rw [sub_add_cancel, ← neg_sub x y, tl1Norm_neg] at h
    linarith

/-- Upper bound on `tl1Norm a x` by `(Fintype.card ι : ℝ) * (a + 1)` for `0 < a`. -/
theorem tl1Norm_le_card_mul_add_one {ι : Type*} [Fintype ι] {a : ℝ} {x : ι → ℝ}
    (ha : 0 < a) :
    tl1Norm a x ≤ (Fintype.card ι : ℝ) * (a + 1) := by
  rw [tl1Norm_def]
  calc
    ∑ i, tl1Penalty a (x i)
      ≤ ∑ _ : ι, (a + 1) := Finset.sum_le_sum fun _ _ ↦ tl1Penalty_le_add_one ha
    _ = (Fintype.card ι : ℝ) * (a + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Comparison of `tl1Norm a x` with the scaled $\ell_1$ norm `(a + 1) / a * ∑ i, |x i|`
for `0 < a`. -/
theorem tl1Norm_le_mul_sum_abs {ι : Type*} [Fintype ι] {a : ℝ} {x : ι → ℝ} (ha : 0 < a) :
    tl1Norm a x ≤ (a + 1) / a * ∑ i, |x i| := by
  rw [tl1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ tl1Penalty_le_mul_abs ha

/-- Continuity of `tl1Norm a` for `0 < a`. -/
theorem continuous_tl1Norm {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Continuous (tl1Norm (ι := ι) a) := by
  have h := continuous_tl1Penalty ha
  change Continuous fun x : ι → ℝ ↦ ∑ i, tl1Penalty a (x i)
  fun_prop

/-- As `a → ∞`, `tl1Norm a x` converges to the $\ell_1$ norm `∑ i, |x i|`. -/
theorem tendsto_tl1Norm_atTop {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Tendsto (fun a ↦ tl1Norm a x) atTop (𝓝 (∑ i, |x i|)) :=
  tendsto_finsetSum Finset.univ fun _ _ ↦ tendsto_tl1Penalty_atTop _

/-- As `a → 0⁺`, `tl1Norm a x` converges to the $\ell_0$ support cardinality
`((Finset.univ.filter (fun i ↦ x i ≠ 0)).card : ℝ)`. -/
theorem tendsto_tl1Norm_nhdsWithin_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Tendsto (fun a ↦ tl1Norm a x) (𝓝[>] 0)
      (𝓝 ((Finset.univ.filter (fun i ↦ x i ≠ 0)).card : ℝ)) := by
  have hsum : Tendsto (fun a ↦ tl1Norm a x) (𝓝[>] 0)
      (𝓝 (∑ i : ι, if x i = 0 then (0 : ℝ) else 1)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_tl1Penalty_nhdsWithin_zero (x i)
  have hcard : (∑ i : ι, if x i = 0 then (0 : ℝ) else 1) =
      ((Finset.univ.filter (fun i ↦ x i ≠ 0)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0 <;> simp [hi]
  rwa [hcard] at hsum

end VectorTL1

end Papers.arxiv_2406_00571
