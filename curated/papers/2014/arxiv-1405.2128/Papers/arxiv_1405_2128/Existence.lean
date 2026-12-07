module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Cai, "Variational Image
   Segmentation Model Coupled with Image Restoration Achievements", arXiv:1405.2128 (v1),
   https://arxiv.org/abs/1405.2128. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2128.Defs
import PaperLib.Analysis.Convex.BanachStrongConvex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.BoundedVariation.Ball

/-!
# Section 2 and Existence-Uniqueness Theorem (Theorem 1)

This module establishes the quadratic structure, continuity, strict convexity, and coercivity
of the piecewise-constant segmentation fidelity `segFidelity` on `L²(Ω)` for bounded open
planar domains `Ω ⊆ ℝ²`, proves Theorem 1 (existence and uniqueness of the minimizer `g` for
fixed `(u, c)` in the coupled variational model) via Banach strong-convexity minimization,
verifies convexity and continuity for the Gaussian and impulsive data fidelity terms along
with the inpainting and single-channel vector reductions, and instantiates the theorem on a
concrete non-degenerate two-phase partition of the unit square `(0, 1)²`.

All results are proved under the standard Lean axioms.
-/

public section

open MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_1405_2128

/-! ### Finite Measure on Bounded Planar Domains and Weighted Mean Image -/

/-- A bounded open planar domain `Ω ⊆ ℝ²` carries a finite restricted Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBounded {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane)) :
    IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩

/-- The `L²(Ω)` norm squared equals the integral of the pointwise square over `Ω`. -/
private theorem l2Domain_norm_sq_eq_integral {Ω : TopologicalSpace.Opens ImagePlane}
    (h : L2Domain Ω) :
    ‖h‖ ^ 2 = ∫ x in (Ω : Set ImagePlane), (h x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change h x * h x = (h x) ^ 2
  rw [sq]

/-- Pointwise upper bound `u i x ≤ 1` for a simplex partition on `Ω`. -/
private theorem simplex_le_one {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} (hu_simp : IsSimplexPartition Ω u)
    {x : ImagePlane} (hx : x ∈ (Ω : Set ImagePlane)) (i : Fin K) :
    u i x ≤ 1 := by
  have h := isSimplexPartition_iff.mp hu_simp x hx
  have hle : u i x ≤ ∑ j : Fin K, u j x :=
    Finset.single_le_sum (f := fun j ↦ u j x) (fun j _ ↦ h.1 j) (Finset.mem_univ i)
  linarith [h.2]

/-- The weighted mean function `x ↦ ∑ i, c i * u i x` belongs to `L²(Ω)` whenever `Ω` is
bounded and `u` is a measurable simplex partition. -/
theorem memLp_weightedMeanFun {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) :
    MemLp (fun x ↦ ∑ i : Fin K, c i * u i x) 2 (volume.restrict (Ω : Set ImagePlane)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin K, c i * u i x)
      (volume.restrict (Ω : Set ImagePlane)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hu_meas i).const_mul (c i)
  refine MemLp.of_bound hmeas (∑ i : Fin K, |c i|) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  calc
    |∑ i : Fin K, c i * u i x| ≤ ∑ i : Fin K, |c i * u i x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin K, |c i| * u i x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ((isSimplexPartition_iff.mp hu_simp x hx).1 i)]
    _ ≤ ∑ i : Fin K, |c i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle1 : u i x ≤ 1 := simplex_le_one hu_simp hx i
      nlinarith [abs_nonneg (c i)]

/-- The `L²(Ω)` element representing the weighted mean image `x ↦ ∑ i, c i * u i x`. -/
noncomputable def weightedMean {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) : L2Domain Ω := by
  classical
  exact if h : MemLp (fun x ↦ ∑ i : Fin K, c i * u i x) 2
      (volume.restrict (Ω : Set ImagePlane)) then
    h.toLp (fun x ↦ ∑ i : Fin K, c i * u i x)
  else 0

/-- Characterization of `weightedMean` when the weighted sum lies in `L²(Ω)`. -/
theorem weightedMean_of_memLp {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} {c : Fin K → ℝ}
    (h : MemLp (fun x ↦ ∑ i : Fin K, c i * u i x) 2
      (volume.restrict (Ω : Set ImagePlane))) :
    weightedMean Ω u c = h.toLp (fun x ↦ ∑ i : Fin K, c i * u i x) := by
  classical
  simp [weightedMean, h]

/-- Almost-everywhere evaluation of `weightedMean` on a bounded domain `Ω`. -/
theorem weightedMean_ae_eq {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) :
    (weightedMean Ω u c : ImagePlane → ℝ) =ᵐ[volume.restrict (Ω : Set ImagePlane)]
      fun x ↦ ∑ i : Fin K, c i * u i x := by
  have hmem := memLp_weightedMeanFun hΩ_bdd hu_meas hu_simp c
  rw [weightedMean_of_memLp hmem]
  exact hmem.coeFn_toLp

/-! ### Quadratic Structure, Continuity, Strict Convexity, and Coercivity of `segFidelity` -/

/-- Integrability of `c_i² u_i` on a bounded domain `Ω`. -/
private theorem integrable_const_sq_mul_u {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) (i : Fin K) :
    Integrable (fun x ↦ c i ^ 2 * u i x) (volume.restrict (Ω : Set ImagePlane)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  refine Integrable.mono' (integrable_const (c i ^ 2)) ((hu_meas i).const_mul (c i ^ 2)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (c i)),
    abs_of_nonneg ((isSimplexPartition_iff.mp hu_simp x hx).1 i)]
  have hle1 : u i x ≤ 1 := simplex_le_one hu_simp hx i
  nlinarith [sq_nonneg (c i)]

/-- Integrability of `(g x - c i)² * u i x` on a bounded domain `Ω`. -/
private theorem integrable_segTerm {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) (g : L2Domain Ω) (i : Fin K) :
    Integrable (fun x ↦ (g x - c i) ^ 2 * u i x) (volume.restrict (Ω : Set ImagePlane)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hg_sq : Integrable (fun x ↦ (g x) ^ 2) (volume.restrict (Ω : Set ImagePlane)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).integrable_sq
  have hdom : Integrable (fun x ↦ 2 * (g x) ^ 2 + 2 * c i ^ 2)
      (volume.restrict (Ω : Set ImagePlane)) :=
    (hg_sq.const_mul 2).add (integrable_const (2 * c i ^ 2))
  have hmeas : AEStronglyMeasurable (fun x ↦ (g x - c i) ^ 2 * u i x)
      (volume.restrict (Ω : Set ImagePlane)) :=
    (((Lp.aestronglyMeasurable g).sub aestronglyMeasurable_const).pow 2).mul (hu_meas i)
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hui0 : 0 ≤ u i x := (isSimplexPartition_iff.mp hu_simp x hx).1 i
  have hui1 : u i x ≤ 1 := simplex_le_one hu_simp hx i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hui0)]
  have hsq : (g x - c i) ^ 2 ≤ 2 * (g x) ^ 2 + 2 * c i ^ 2 := by
    nlinarith [sq_nonneg (g x + c i)]
  have hmul : (g x - c i) ^ 2 * u i x ≤ (g x - c i) ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hui1 (sq_nonneg _)
  linarith

/-- Quadratic completion identity for `segFidelity`: on a bounded open domain `Ω` with a
measurable simplex partition `u`, `segFidelity Ω u c g` splits into the squared `L²` distance
to `weightedMean Ω u c` plus a non-negative constant independent of `g`. -/
theorem segFidelity_eq_norm_sq_add {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) (g : L2Domain Ω) :
    segFidelity Ω u c g =
      ‖g - weightedMean Ω u c‖ ^ 2 +
        ((∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), c i ^ 2 * u i x) -
          ‖weightedMean Ω u c‖ ^ 2) := by
  let μ := volume.restrict (Ω : Set ImagePlane)
  let m : L2Domain Ω := weightedMean Ω u c
  have hm_ae : (m : ImagePlane → ℝ) =ᵐ[μ] fun x ↦ ∑ i : Fin K, c i * u i x :=
    weightedMean_ae_eq hΩ_bdd hu_meas hu_simp c
  have hsub_ae : ((g - m : L2Domain Ω) : ImagePlane → ℝ) =ᵐ[μ] fun x ↦ g x - m x :=
    Lp.coeFn_sub g m
  have hnorm_sub : ‖g - m‖ ^ 2 = ∫ x in (Ω : Set ImagePlane), (g x - m x) ^ 2 := by
    rw [l2Domain_norm_sq_eq_integral (g - m)]
    refine integral_congr_ae ?_
    filter_upwards [hsub_ae] with x hx
    rw [hx]
  have hnorm_m : ‖m‖ ^ 2 = ∫ x in (Ω : Set ImagePlane), (m x) ^ 2 :=
    l2Domain_norm_sq_eq_integral m
  have hint_seg : ∀ i : Fin K, Integrable (fun x ↦ (g x - c i) ^ 2 * u i x) μ :=
    integrable_segTerm hΩ_bdd hu_meas hu_simp c g
  have hint_c : ∀ i : Fin K, Integrable (fun x ↦ c i ^ 2 * u i x) μ :=
    integrable_const_sq_mul_u hΩ_bdd hu_meas hu_simp c
  have hint_sub_sq : Integrable (fun x ↦ (g x - m x) ^ 2) μ := by
    have hgm : Integrable (fun x ↦ ((g - m : L2Domain Ω) x) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (g - m)).integrable_sq
    refine hgm.congr ?_
    filter_upwards [hsub_ae] with x hx
    rw [hx]
  have hint_m_sq : Integrable (fun x ↦ (m x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp m).integrable_sq
  have hint_sum_c : Integrable (fun x ↦ ∑ i : Fin K, c i ^ 2 * u i x) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_c i
  have hpt :
      (fun x ↦ ∑ i : Fin K, (g x - c i) ^ 2 * u i x) =ᵐ[μ]
        fun x ↦ (g x - m x) ^ 2 + ((∑ i : Fin K, c i ^ 2 * u i x) - (m x) ^ 2) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hm_ae] with x hx hmx
    have hsum1 : ∑ i : Fin K, u i x = 1 := (isSimplexPartition_iff.mp hu_simp x hx).2
    have hexpand :
        ∑ i : Fin K, (g x - c i) ^ 2 * u i x =
          (g x) ^ 2 * (∑ i : Fin K, u i x) - 2 * g x * (∑ i : Fin K, c i * u i x) +
            ∑ i : Fin K, c i ^ 2 * u i x := by
      calc
        ∑ i : Fin K, (g x - c i) ^ 2 * u i x
            = ∑ i : Fin K,
                (((g x) ^ 2 * u i x - 2 * g x * (c i * u i x)) + c i ^ 2 * u i x) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = (∑ i : Fin K, ((g x) ^ 2 * u i x - 2 * g x * (c i * u i x))) +
              ∑ i : Fin K, c i ^ 2 * u i x := Finset.sum_add_distrib
        _ = ((∑ i : Fin K, (g x) ^ 2 * u i x) - ∑ i : Fin K, 2 * g x * (c i * u i x)) +
              ∑ i : Fin K, c i ^ 2 * u i x := by rw [Finset.sum_sub_distrib]
        _ = (g x) ^ 2 * (∑ i : Fin K, u i x) - 2 * g x * (∑ i : Fin K, c i * u i x) +
              ∑ i : Fin K, c i ^ 2 * u i x := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexpand, hsum1, ← hmx]
    ring
  have hint_diff_cm : Integrable (fun x ↦ (∑ i : Fin K, c i ^ 2 * u i x) - (m x) ^ 2) μ :=
    hint_sum_c.sub hint_m_sq
  rw [segFidelity_def, ← integral_finsetSum Finset.univ (fun i _ ↦ hint_seg i),
    integral_congr_ae hpt, integral_add hint_sub_sq hint_diff_cm,
    integral_sub hint_sum_c hint_m_sq,
    integral_finsetSum Finset.univ (fun i _ ↦ hint_c i)]
  change (∫ x in (Ω : Set ImagePlane), (g x - m x) ^ 2) +
      ((∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), c i ^ 2 * u i x) -
        ∫ x in (Ω : Set ImagePlane), (m x) ^ 2) = _
  rw [← hnorm_sub, ← hnorm_m]

/-- Non-negativity of the `g`-independent variance constant in `segFidelity_eq_norm_sq_add`. -/
theorem segFidelity_const_nonneg {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) :
    0 ≤ (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), c i ^ 2 * u i x) -
      ‖weightedMean Ω u c‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set ImagePlane)
  let m : L2Domain Ω := weightedMean Ω u c
  have hm_ae : (m : ImagePlane → ℝ) =ᵐ[μ] fun x ↦ ∑ i : Fin K, c i * u i x :=
    weightedMean_ae_eq hΩ_bdd hu_meas hu_simp c
  have hnorm_m : ‖m‖ ^ 2 = ∫ x in (Ω : Set ImagePlane), (m x) ^ 2 :=
    l2Domain_norm_sq_eq_integral m
  have hint_c : ∀ i : Fin K, Integrable (fun x ↦ c i ^ 2 * u i x) μ :=
    integrable_const_sq_mul_u hΩ_bdd hu_meas hu_simp c
  have hint_sum_c : Integrable (fun x ↦ ∑ i : Fin K, c i ^ 2 * u i x) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_c i
  have hint_m_sq : Integrable (fun x ↦ (m x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp m).integrable_sq
  rw [hnorm_m, ← integral_finsetSum Finset.univ (fun i _ ↦ hint_c i),
    ← integral_sub hint_sum_c hint_m_sq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hm_ae] with x hx hmx
  have hsum1 : ∑ i : Fin K, u i x = 1 := (isSimplexPartition_iff.mp hu_simp x hx).2
  have hnonneg : 0 ≤ ∑ i : Fin K, (c i - m x) ^ 2 * u i x :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) ((isSimplexPartition_iff.mp hu_simp x hx).1 i)
  have hexpand :
      ∑ i : Fin K, (c i - m x) ^ 2 * u i x =
        (∑ i : Fin K, c i ^ 2 * u i x) - 2 * m x * (∑ i : Fin K, c i * u i x) +
          (m x) ^ 2 * (∑ i : Fin K, u i x) := by
    calc
      ∑ i : Fin K, (c i - m x) ^ 2 * u i x
          = ∑ i : Fin K,
              ((c i ^ 2 * u i x - 2 * m x * (c i * u i x)) + (m x) ^ 2 * u i x) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (∑ i : Fin K, (c i ^ 2 * u i x - 2 * m x * (c i * u i x))) +
            ∑ i : Fin K, (m x) ^ 2 * u i x := Finset.sum_add_distrib
      _ = ((∑ i : Fin K, c i ^ 2 * u i x) - ∑ i : Fin K, 2 * m x * (c i * u i x)) +
            ∑ i : Fin K, (m x) ^ 2 * u i x := by rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin K, c i ^ 2 * u i x) - 2 * m x * (∑ i : Fin K, c i * u i x) +
            (m x) ^ 2 * (∑ i : Fin K, u i x) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand, hsum1, ← hmx] at hnonneg
  change 0 ≤ (∑ i : Fin K, c i ^ 2 * u i x) - (m x) ^ 2
  linarith

/-- Affine combination identity for `segFidelity`: for any `a + b = 1`,
`Ψ(u, c, a g₁ + b g₂) = a Ψ(u, c, g₁) + b Ψ(u, c, g₂) - a b ‖g₁ - g₂‖²`. -/
theorem segFidelity_affine_comb {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ)
    (g₁ g₂ : L2Domain Ω) {a b : ℝ} (hab : a + b = 1) :
    segFidelity Ω u c (a • g₁ + b • g₂) =
      a * segFidelity Ω u c g₁ + b * segFidelity Ω u c g₂ - a * b * ‖g₁ - g₂‖ ^ 2 := by
  let m : L2Domain Ω := weightedMean Ω u c
  let C : ℝ :=
    (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), c i ^ 2 * u i x) - ‖m‖ ^ 2
  rw [segFidelity_eq_norm_sq_add hΩ_bdd hu_meas hu_simp c (a • g₁ + b • g₂),
    segFidelity_eq_norm_sq_add hΩ_bdd hu_meas hu_simp c g₁,
    segFidelity_eq_norm_sq_add hΩ_bdd hu_meas hu_simp c g₂]
  change ‖a • g₁ + b • g₂ - m‖ ^ 2 + C =
    a * (‖g₁ - m‖ ^ 2 + C) + b * (‖g₂ - m‖ ^ 2 + C) - a * b * ‖g₁ - g₂‖ ^ 2
  let v₁ : L2Domain Ω := g₁ - m
  let v₂ : L2Domain Ω := g₂ - m
  have hcomb : a • g₁ + b • g₂ - m = a • v₁ + b • v₂ := by
    have h1m : m = (a + b) • m := by rw [hab, one_smul]
    dsimp only [v₁, v₂]
    rw [smul_sub, smul_sub]
    calc
      a • g₁ + b • g₂ - m = a • g₁ + b • g₂ - (a • m + b • m) := by
        rw [← add_smul, ← h1m]
      _ = (a • g₁ - a • m) + (b • g₂ - b • m) := by abel
  have hdiff : g₁ - g₂ = v₁ - v₂ := by
    dsimp only [v₁, v₂]; abel
  rw [hcomb, hdiff]
  have h1 : ‖a • v₁ + b • v₂‖ ^ 2 =
      a ^ 2 * ‖v₁‖ ^ 2 + 2 * a * b * ⟪v₁, v₂⟫ + b ^ 2 * ‖v₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h2 : ‖v₁ - v₂‖ ^ 2 = ‖v₁‖ ^ 2 - 2 * ⟪v₁, v₂⟫ + ‖v₂‖ ^ 2 :=
    norm_sub_sq_real v₁ v₂
  rw [h1, h2]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  change a ^ 2 * ‖v₁‖ ^ 2 + 2 * a * (1 - a) * ⟪v₁, v₂⟫ + (1 - a) ^ 2 * ‖v₂‖ ^ 2 + C =
    a * (‖v₁‖ ^ 2 + C) + (1 - a) * (‖v₂‖ ^ 2 + C) -
      a * (1 - a) * (‖v₁‖ ^ 2 - 2 * ⟪v₁, v₂⟫ + ‖v₂‖ ^ 2)
  ring

/-- Continuity of `g ↦ segFidelity Ω u c g` on `L²(Ω)`. -/
theorem continuous_segFidelity {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) :
    Continuous (segFidelity Ω u c) := by
  have heq : segFidelity Ω u c = fun g : L2Domain Ω ↦
      ‖g - weightedMean Ω u c‖ ^ 2 +
        ((∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), c i ^ 2 * u i x) -
          ‖weightedMean Ω u c‖ ^ 2) := by
    funext g
    exact segFidelity_eq_norm_sq_add hΩ_bdd hu_meas hu_simp c g
  rw [heq]
  exact (((continuous_id.sub continuous_const).norm).pow 2).add continuous_const

/-- Strict convexity of `g ↦ segFidelity Ω u c g` on `L²(Ω)`. -/
theorem strictConvexOn_segFidelity {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) :
    StrictConvexOn ℝ Set.univ (segFidelity Ω u c) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ hne a b ha hb hab ↦ ?_⟩
  rw [segFidelity_affine_comb hΩ_bdd hu_meas hu_simp c g₁ g₂ hab]
  have hnorm_pos : 0 < ‖g₁ - g₂‖ ^ 2 := by
    have : 0 < ‖g₁ - g₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hterm_pos : 0 < a * b * ‖g₁ - g₂‖ ^ 2 := by positivity
  simp only [smul_eq_mul]
  linarith

/-- Lower bound `‖g - weightedMean Ω u c‖² ≤ segFidelity Ω u c g`. -/
theorem norm_sub_weightedMean_sq_le_segFidelity {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) (g : L2Domain Ω) :
    ‖g - weightedMean Ω u c‖ ^ 2 ≤ segFidelity Ω u c g := by
  rw [segFidelity_eq_norm_sq_add hΩ_bdd hu_meas hu_simp c g]
  linarith [segFidelity_const_nonneg hΩ_bdd hu_meas hu_simp c]

/-- Coercivity estimate for `segFidelity` (Appendix):
`‖g‖ ≤ √(Ψ(u, c, g)) + ‖∑_i c_i u_i‖`. -/
theorem norm_le_sqrt_segFidelity_add {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u) (c : Fin K → ℝ) (g : L2Domain Ω) :
    ‖g‖ ≤ Real.sqrt (segFidelity Ω u c g) + ‖weightedMean Ω u c‖ := by
  have hsq := norm_sub_weightedMean_sq_le_segFidelity hΩ_bdd hu_meas hu_simp c g
  have hdiff : ‖g - weightedMean Ω u c‖ ≤ Real.sqrt (segFidelity Ω u c g) := by
    calc
      ‖g - weightedMean Ω u c‖ = Real.sqrt (‖g - weightedMean Ω u c‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (segFidelity Ω u c g) := Real.sqrt_le_sqrt hsq
  have htri : ‖g‖ ≤ ‖g - weightedMean Ω u c‖ + ‖weightedMean Ω u c‖ := by
    calc
      ‖g‖ = ‖(g - weightedMean Ω u c) + weightedMean Ω u c‖ := by abel_nf
      _ ≤ ‖g - weightedMean Ω u c‖ + ‖weightedMean Ω u c‖ := norm_add_le _ _
  linarith

/-- Appendix coercivity inequality (`VSM-IR.tex:1028`): when `0 ≤ μ`, `0 < λ`, `0 ≤ Φ g`, and
every phase has finite total variation on `Ω`,
`‖g‖ ≤ (√K / √λ) √((E(u, c, g)).toReal) + ‖∑_i c_i u_i‖`. -/
theorem norm_le_sqrt_generalEnergy_add {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    {Φ : L2Domain Ω → ℝ} {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u)
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤)
    (c : Fin K → ℝ) (g : L2Domain Ω)
    (hΦ_nonneg : 0 ≤ Φ g) :
    ‖g‖ ≤ Real.sqrt (K : ℝ) / Real.sqrt lam *
        Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal + ‖weightedMean Ω u c‖ := by
  by_cases hK : K = 0
  · subst hK
    have hΩ_empty : (Ω : Set ImagePlane) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := (isSimplexPartition_iff.mp hu_simp x hx).2
      simp at h1
    have hμ0 : volume.restrict (Ω : Set ImagePlane) = 0 := by
      rw [hΩ_empty, Measure.restrict_empty]
    have hg0 : ‖g‖ = 0 := by
      have hsq0 : ‖g‖ ^ 2 = 0 := by
        rw [l2Domain_norm_sq_eq_integral]
        let f0 : ImagePlane → ℝ := fun x ↦ (g x) ^ 2
        change ∫ x, f0 x ∂(volume.restrict (Ω : Set ImagePlane)) = 0
        rw [hμ0, integral_zero_measure]
      exact sq_eq_zero_iff.mp hsq0
    rw [hg0]
    have h1 : 0 ≤ Real.sqrt ((0 : ℕ) : ℝ) / Real.sqrt lam *
        Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal := by positivity
    linarith [norm_nonneg (weightedMean Ω u c)]
  · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      have : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
      exact_mod_cast this
    have hsqrtK : 1 ≤ Real.sqrt (K : ℝ) := by
      simpa using Real.sqrt_le_sqrt hK1
    have hTV : 0 ≤ (totalVariationSum Ω u).toReal := ENNReal.toReal_nonneg
    have hE_ge : lam * segFidelity Ω u c g ≤ (generalEnergy Ω μ lam Φ u c g).toReal := by
      rw [generalEnergy_toReal_eq μ lam Φ c g hu_bv]
      nlinarith [mul_nonneg hμ hΦ_nonneg, hTV]
    have hdiv : segFidelity Ω u c g ≤ (generalEnergy Ω μ lam Φ u c g).toReal / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    have hsqrt_le : Real.sqrt (segFidelity Ω u c g) ≤
        Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal / Real.sqrt lam := by
      calc
        Real.sqrt (segFidelity Ω u c g)
            ≤ Real.sqrt ((generalEnergy Ω μ lam Φ u c g).toReal / lam) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal / Real.sqrt lam :=
            Real.sqrt_div' (generalEnergy Ω μ lam Φ u c g).toReal hlam.le
    have hsqrt_mul : Real.sqrt (segFidelity Ω u c g) ≤
        Real.sqrt (K : ℝ) / Real.sqrt lam *
          Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal := by
      have hnonneg :
          0 ≤ Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal / Real.sqrt lam := by
        positivity
      calc
        Real.sqrt (segFidelity Ω u c g)
            ≤ 1 * (Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal / Real.sqrt lam) := by
              linarith
        _ ≤ Real.sqrt (K : ℝ) *
              (Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal / Real.sqrt lam) :=
              mul_le_mul_of_nonneg_right hsqrtK hnonneg
        _ = Real.sqrt (K : ℝ) / Real.sqrt lam *
              Real.sqrt (generalEnergy Ω μ lam Φ u c g).toReal := by ring
    linarith [norm_le_sqrt_segFidelity_add hΩ_bdd hu_meas hu_simp c g, hsqrt_mul]

/-! ### Theorem 1: Existence and Uniqueness of the Minimizer `g` -/

/-- Existence and uniqueness of the minimizer `g ∈ L²(Ω)` of the coupled variational energy
for any finite-TV relaxed simplex partition `u`, without requiring non-negativity of `Φ`. -/
theorem existsUnique_minimizer_generalEnergy_of_simplex {K : ℕ}
    {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    {Φ : L2Domain Ω → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_cont : Continuous Φ)
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_simp : IsSimplexPartition Ω u)
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤)
    (c : Fin K → ℝ) :
    ∃! gStar : L2Domain Ω, IsMinOn (generalEnergy Ω μ lam Φ u c) Set.univ gStar := by
  obtain ⟨tv, _, htv_eq⟩ := totalVariationSum_eq_coe_of_ne_top hu_bv
  let E_real : L2Domain Ω → ℝ := fun g ↦ μ * Φ g + lam * segFidelity Ω u c g + tv
  have hE_eq : generalEnergy Ω μ lam Φ u c = fun g ↦ (E_real g : EReal) := by
    funext g
    rw [generalEnergy_def, htv_eq, ← EReal.coe_add]
  have hstrong : StrongConvexOn Set.univ (2 * lam) E_real := by
    refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
    have hΦ_ineq : Φ (a • g₁ + b • g₂) ≤ a * Φ g₁ + b * Φ g₂ := by
      simpa [smul_eq_mul] using hΦ_conv.2 (mem_univ g₁) (mem_univ g₂) ha hb hab
    have hseg_eq := segFidelity_affine_comb hΩ_bdd hu_meas hu_simp c g₁ g₂ hab
    have h1 : μ * Φ (a • g₁ + b • g₂) ≤ μ * (a * Φ g₁ + b * Φ g₂) :=
      mul_le_mul_of_nonneg_left hΦ_ineq hμ
    have hTV : tv = a * tv + b * tv := by
      calc
        tv = (a + b) * tv := by rw [hab, one_mul]
        _ = a * tv + b * tv := add_mul a b tv
    dsimp only [E_real]
    simp only [smul_eq_mul]
    rw [hseg_eq]
    have htwo : 2 * lam / 2 = lam := by ring
    rw [htwo]
    linarith
  have hbc : ConvexAnalysis.IsBanachStronglyConvexWith lam (generalEnergy Ω μ lam Φ u c) := by
    rw [hE_eq]
    exact (ConvexAnalysis.isBanachStronglyConvexWith_coe_iff hlam.le).mpr hstrong
  have hcont_real : Continuous E_real :=
    ((continuous_const.mul hΦ_cont).add
      (continuous_const.mul (continuous_segFidelity hΩ_bdd hu_meas hu_simp c))).add
      continuous_const
  have hcont_ereal : Continuous (generalEnergy Ω μ lam Φ u c) := by
    rw [hE_eq]
    exact EReal.continuous_coe_iff.mpr hcont_real
  have hlsc : LowerSemicontinuous (generalEnergy Ω μ lam Φ u c) :=
    hcont_ereal.lowerSemicontinuous
  have hdom : ∃ x₀ ∈ (Set.univ : Set (L2Domain Ω)), generalEnergy Ω μ lam Φ u c x₀ ≠ ⊤ := by
    refine ⟨0, mem_univ 0, ?_⟩
    rw [hE_eq]
    exact EReal.coe_ne_top _
  obtain ⟨gStar, ⟨_, _, hgStar_min⟩, hgStar_uniq⟩ :=
    hbc.existsUnique_isMinOn hlam hlsc isClosed_univ convex_univ hdom
  refine ⟨gStar, hgStar_min, fun g hg ↦ ?_⟩
  have hg_top : generalEnergy Ω μ lam Φ u c g ≠ ⊤ := by
    rw [hE_eq]
    exact EReal.coe_ne_top _
  exact hgStar_uniq g ⟨mem_univ g, hg_top, hg⟩

/-- Theorem 1 (`thm:existence`, `VSM-IR.tex:296–299`): for any finite-TV binary partition `u` on
a bounded open domain `Ω ⊆ ℝ²`, fixed class means `c`, `0 ≤ μ`, `0 < λ`, and convex continuous
data fidelity `Φ`, there exists a unique minimizer `g ∈ L²(Ω)` of `generalEnergy`. -/
theorem existsUnique_minimizer_generalEnergy {K : ℕ}
    {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    {Φ : L2Domain Ω → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_cont : Continuous Φ)
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_bin : IsBinaryPartition Ω u)
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤)
    (c : Fin K → ℝ) :
    ∃! gStar : L2Domain Ω, IsMinOn (generalEnergy Ω μ lam Φ u c) Set.univ gStar :=
  existsUnique_minimizer_generalEnergy_of_simplex
    hΩ_bdd hμ hlam hΦ_conv hΦ_cont hu_meas hu_bin.toSimplex hu_bv c

/-- Operator-composed form of Theorem 1: for a continuous linear operator
`A : L²(Ω) →L[ℝ] L²(Ω)` and convex continuous `Φ₀ : L²(Ω) → ℝ`, the coupled energy with
fidelity `g ↦ Φ₀ (A g)` admits a unique minimizer in `L²(Ω)`. -/
theorem existsUnique_minimizer_generalEnergy_withOp {K : ℕ}
    {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (A : L2Domain Ω →L[ℝ] L2Domain Ω)
    {Φ₀ : L2Domain Ω → ℝ} (hΦ₀_conv : ConvexOn ℝ Set.univ Φ₀) (hΦ₀_cont : Continuous Φ₀)
    {u : Fin K → ImagePlane → ℝ}
    (hu_meas : ∀ i : Fin K, AEStronglyMeasurable (u i) (volume.restrict (Ω : Set ImagePlane)))
    (hu_bin : IsBinaryPartition Ω u)
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤)
    (c : Fin K → ℝ) :
    ∃! gStar : L2Domain Ω,
      IsMinOn (generalEnergy Ω μ lam (fun g ↦ Φ₀ (A g)) u c) Set.univ gStar := by
  have hconv : ConvexOn ℝ Set.univ (fun g ↦ Φ₀ (A g)) := by
    refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul]
    exact hΦ₀_conv.2 (mem_univ (A g₁)) (mem_univ (A g₂)) ha hb hab
  have hcont : Continuous (fun g ↦ Φ₀ (A g)) := hΦ₀_cont.comp A.continuous
  exact existsUnique_minimizer_generalEnergy
    hΩ_bdd hμ hlam hconv hcont hu_meas hu_bin hu_bv c

/-! ### Gaussian and Impulsive Fidelities and Inpainting / Vector Reductions -/

/-- The Gaussian data fidelity equals the squared `L²(Ω)` distance `‖f - Ag‖²`. -/
theorem gaussianFidelity_eq_norm_sq (Ω : TopologicalSpace.Opens ImagePlane)
    (f Ag : L2Domain Ω) :
    gaussianFidelity Ω f Ag = ‖f - Ag‖ ^ 2 := by
  rw [gaussianFidelity_def, l2Domain_norm_sq_eq_integral (f - Ag)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f Ag] with x hx
  rw [hx, Pi.sub_apply]

/-- Continuity of the operator-composed Gaussian data fidelity `g ↦ Φ_Gauss(f, A g)`. -/
theorem continuous_gaussianFidelity_comp (Ω : TopologicalSpace.Opens ImagePlane)
    (f : L2Domain Ω) (A : L2Domain Ω →L[ℝ] L2Domain Ω) :
    Continuous (fun g ↦ gaussianFidelity Ω f (A g)) := by
  have heq : (fun g ↦ gaussianFidelity Ω f (A g)) = fun g ↦ ‖f - A g‖ ^ 2 := by
    funext g
    exact gaussianFidelity_eq_norm_sq Ω f (A g)
  rw [heq]
  exact (((continuous_const.sub A.continuous).norm).pow 2)

/-- Convexity of the operator-composed Gaussian data fidelity `g ↦ Φ_Gauss(f, A g)`. -/
theorem convexOn_gaussianFidelity_comp (Ω : TopologicalSpace.Opens ImagePlane)
    (f : L2Domain Ω) (A : L2Domain Ω →L[ℝ] L2Domain Ω) :
    ConvexOn ℝ Set.univ (fun g ↦ gaussianFidelity Ω f (A g)) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [gaussianFidelity_eq_norm_sq, gaussianFidelity_eq_norm_sq, gaussianFidelity_eq_norm_sq]
  have hcomb : f - A (a • g₁ + b • g₂) = a • (f - A g₁) + b • (f - A g₂) := by
    have h1f : f = (a + b) • f := by rw [hab, one_smul]
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc
      f - (a • A g₁ + b • A g₂) = (a • f + b • f) - (a • A g₁ + b • A g₂) := by
        rw [← add_smul, ← h1f]
      _ = (a • f - a • A g₁) + (b • f - b • A g₂) := by abel
  rw [hcomb]
  have hnorm : ‖a • (f - A g₁) + b • (f - A g₂)‖ ≤ a * ‖f - A g₁‖ + b * ‖f - A g₂‖ := by
    calc
      ‖a • (f - A g₁) + b • (f - A g₂)‖
          ≤ ‖a • (f - A g₁)‖ + ‖b • (f - A g₂)‖ := norm_add_le _ _
      _ = a * ‖f - A g₁‖ + b * ‖f - A g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • (f - A g₁) + b • (f - A g₂)‖ ^ 2 ≤
      (a * ‖f - A g₁‖ + b * ‖f - A g₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hconv_sq : (a * ‖f - A g₁‖ + b * ‖f - A g₂‖) ^ 2 ≤
      a * ‖f - A g₁‖ ^ 2 + b * ‖f - A g₂‖ ^ 2 := by
    have hdiff :
        a * ‖f - A g₁‖ ^ 2 + b * ‖f - A g₂‖ ^ 2 - (a * ‖f - A g₁‖ + b * ‖f - A g₂‖) ^ 2 =
          a * b * (‖f - A g₁‖ - ‖f - A g₂‖) ^ 2 := by
      have ha2 : a ^ 2 = a - a * b := by nlinarith
      have hb2 : b ^ 2 = b - a * b := by nlinarith
      nlinarith [ha2, hb2]
    have hnonneg : 0 ≤ a * b * (‖f - A g₁‖ - ‖f - A g₂‖) ^ 2 := by positivity
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Continuity of the operator-composed impulsive (`L¹`) data fidelity `g ↦ ∫_Ω |f - A g| dx`
on a bounded open domain `Ω`. -/
theorem continuous_impulsiveFidelity_comp {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    (f : L2Domain Ω) (A : L2Domain Ω →L[ℝ] L2Domain Ω) :
    Continuous (fun g ↦ impulsiveFidelity Ω f (A g)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  let μ := volume.restrict (Ω : Set ImagePlane)
  have hint_abs : ∀ h : L2Domain Ω, Integrable (fun x ↦ |h x|) μ := fun h ↦ by
    have h1 : Integrable (fun x ↦ h x) μ := (Lp.memLp h).integrable one_le_two
    exact h1.abs
  have hint_diff : ∀ g : L2Domain Ω, Integrable (fun x ↦ |f x - A g x|) μ := fun g ↦ by
    refine (hint_abs (f - A g)).congr ?_
    filter_upwards [Lp.coeFn_sub f (A g)] with x hx
    rw [hx, Pi.sub_apply]
  have hl1_le : ∀ h : L2Domain Ω, ∀ t : ℝ, 0 < t →
      (∫ x in (Ω : Set ImagePlane), |h x|) ≤
        (t / 2) * (volume (Ω : Set ImagePlane)).toReal + (1 / (2 * t)) * ‖h‖ ^ 2 := by
    intro h t ht
    have hsq_int : Integrable (fun x ↦ (h x) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp h).integrable_sq
    have hmono :
        (∫ x in (Ω : Set ImagePlane), |h x|) ≤
          ∫ x in (Ω : Set ImagePlane), (t / 2 + (1 / (2 * t)) * (h x) ^ 2) := by
      refine integral_mono_ae (hint_abs h)
        ((integrable_const (t / 2)).add (hsq_int.const_mul (1 / (2 * t)))) ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have h2t : 0 < 2 * t := by linarith
      have hmul : (2 * t) * |h x| ≤ t ^ 2 + (h x) ^ 2 := by
        nlinarith [sq_abs (h x), sq_nonneg (t - |h x|)]
      have hdiv := div_le_div_of_nonneg_right hmul h2t.le
      have hlhs : (2 * t) * |h x| / (2 * t) = |h x| := by field_simp [ht.ne']
      have hrhs : (t ^ 2 + (h x) ^ 2) / (2 * t) = t / 2 + 1 / (2 * t) * (h x) ^ 2 := by
        field_simp [ht.ne']
      linarith
    rw [integral_add (integrable_const (t / 2)) (hsq_int.const_mul (1 / (2 * t))),
      integral_const, smul_eq_mul, integral_const_mul, ← l2Domain_norm_sq_eq_integral h] at hmono
    have hmeas_real : μ.real Set.univ = (volume (Ω : Set ImagePlane)).toReal := by
      simp [μ, Measure.real]
    rw [hmeas_real] at hmono
    linarith
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  let vol : ℝ := (volume (Ω : Set ImagePlane)).toReal
  have hvol_nonneg : 0 ≤ vol := ENNReal.toReal_nonneg
  let t : ℝ := ε / (2 * (vol + 1))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let δ : ℝ := Real.sqrt (ε * t) / (‖A‖ + 1)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < Real.sqrt (ε * t) := Real.sqrt_pos.mpr (mul_pos hε ht_pos)
    have : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
    positivity
  refine ⟨δ, hδ_pos, fun g hg ↦ ?_⟩
  rw [Real.dist_eq, impulsiveFidelity_def, impulsiveFidelity_def,
    ← integral_sub (hint_diff g) (hint_diff g₀)]
  have hbound1 :
      |∫ x in (Ω : Set ImagePlane), (|f x - A g x| - |f x - A g₀ x|)| ≤
        ∫ x in (Ω : Set ImagePlane), |(A (g - g₀)) x| := by
    calc
      |∫ x in (Ω : Set ImagePlane), (|f x - A g x| - |f x - A g₀ x|)|
          ≤ ∫ x in (Ω : Set ImagePlane), abs (|f x - A g x| - |f x - A g₀ x|) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x in (Ω : Set ImagePlane), |(A (g - g₀)) x| := by
            refine integral_mono_ae ((hint_diff g).sub (hint_diff g₀)).abs
              (hint_abs (A (g - g₀))) ?_
            have hAsub : ((A (g - g₀) : L2Domain Ω) : ImagePlane → ℝ) =ᵐ[μ]
                fun x ↦ A g x - A g₀ x := by
              rw [map_sub]
              exact Lp.coeFn_sub (A g) (A g₀)
            filter_upwards [hAsub] with x hx
            rw [hx]
            have hrev := abs_abs_sub_abs_le_abs_sub (f x - A g x) (f x - A g₀ x)
            have heq : (f x - A g x) - (f x - A g₀ x) = -(A g x - A g₀ x) := by ring
            rw [heq, abs_neg] at hrev
            exact hrev
  have hbound2 := hl1_le (A (g - g₀)) t ht_pos
  have hAnorm : ‖A (g - g₀)‖ < Real.sqrt (ε * t) := by
    have hg_dist : ‖g - g₀‖ < δ := by simpa [dist_eq_norm] using hg
    have hle : ‖A (g - g₀)‖ ≤ ‖A‖ * ‖g - g₀‖ := A.le_opNorm (g - g₀)
    have hlt : ‖A‖ * ‖g - g₀‖ < (‖A‖ + 1) * δ := by
      have h1 : ‖A‖ * ‖g - g₀‖ ≤ ‖A‖ * δ :=
        mul_le_mul_of_nonneg_left hg_dist.le (norm_nonneg A)
      linarith
    have hmul : (‖A‖ + 1) * δ = Real.sqrt (ε * t) := by
      dsimp only [δ]
      have hne : ‖A‖ + 1 ≠ 0 := by linarith [norm_nonneg A]
      field_simp [hne]
    linarith
  have hAsq : ‖A (g - g₀)‖ ^ 2 < ε * t := by
    have hsq := pow_lt_pow_left₀ hAnorm (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (mul_pos hε ht_pos).le] at hsq
  have hterm1 : (t / 2) * vol < ε / 4 := by
    dsimp only [t]
    have hpos : 0 < vol + 1 := by linarith
    have hlt : vol / (vol + 1) < 1 := by
      rw [div_lt_one hpos]; linarith
    have hcalc : ε / (2 * (vol + 1)) / 2 * vol = (ε / 4) * (vol / (vol + 1)) := by
      field_simp [hpos.ne']
      ring
    rw [hcalc]
    nlinarith
  have hterm2 : (1 / (2 * t)) * ‖A (g - g₀)‖ ^ 2 < ε / 2 := by
    have hpos : 0 < 1 / (2 * t) := by positivity
    have hmul : (1 / (2 * t)) * ‖A (g - g₀)‖ ^ 2 < (1 / (2 * t)) * (ε * t) :=
      mul_lt_mul_of_pos_left hAsq hpos
    have hsimp : (1 / (2 * t)) * (ε * t) = ε / 2 := by field_simp [ht_pos.ne']
    linarith
  linarith

/-- Convexity of the operator-composed impulsive (`L¹`) data fidelity `g ↦ ∫_Ω |f - A g| dx`
on a bounded open domain `Ω`. -/
theorem convexOn_impulsiveFidelity_comp {Ω : TopologicalSpace.Opens ImagePlane}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set ImagePlane))
    (f : L2Domain Ω) (A : L2Domain Ω →L[ℝ] L2Domain Ω) :
    ConvexOn ℝ Set.univ (fun g ↦ impulsiveFidelity Ω f (A g)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ImagePlane)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  let μ := volume.restrict (Ω : Set ImagePlane)
  have hint_diff : ∀ g : L2Domain Ω, Integrable (fun x ↦ |f x - A g x|) μ := fun g ↦ by
    have h1 : Integrable (fun x ↦ |(f - A g) x|) μ :=
      ((Lp.memLp (f - A g)).integrable one_le_two).abs
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_sub f (A g)] with x hx
    rw [hx, Pi.sub_apply]
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [impulsiveFidelity_def, impulsiveFidelity_def, impulsiveFidelity_def]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint_diff g₁).const_mul a) ((hint_diff g₂).const_mul b)]
  refine integral_mono_ae (hint_diff (a • g₁ + b • g₂))
    (((hint_diff g₁).const_mul a).add ((hint_diff g₂).const_mul b)) ?_
  have hAcomb : ((A (a • g₁ + b • g₂) : L2Domain Ω) : ImagePlane → ℝ) =ᵐ[μ]
      fun x ↦ a * A g₁ x + b * A g₂ x := by
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (a • A g₁) (b • A g₂),
      Lp.coeFn_smul a (A g₁), Lp.coeFn_smul b (A g₂)] with x hadd hsm1 hsm2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2
    rw [hadd, hsm1, hsm2]
  filter_upwards [hAcomb] with x hx
  rw [hx]
  have hsplit : f x - (a * A g₁ x + b * A g₂ x) =
      a * (f x - A g₁ x) + b * (f x - A g₂ x) := by
    have : (a + b) * f x = f x := by rw [hab, one_mul]
    linarith
  rw [hsplit]
  calc
    |a * (f x - A g₁ x) + b * (f x - A g₂ x)|
        ≤ |a * (f x - A g₁ x)| + |b * (f x - A g₂ x)| := abs_add_le _ _
    _ = a * |f x - A g₁ x| + b * |f x - A g₂ x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Reduction of the inpainting model Eq. `(8)` to the general model Eq. `(7)` with Gaussian
data fidelity when no pixels are missing (`Ω' = ∅`). -/
theorem inpaintingEnergy_empty_eq_generalEnergy {K : ℕ}
    (Ω : TopologicalSpace.Opens ImagePlane) (μ lam : ℝ)
    (f : L2Domain Ω) (A : L2Domain Ω → L2Domain Ω)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) :
    inpaintingEnergy Ω ∅ μ lam f A u c g =
      generalEnergy Ω μ lam (fun g' ↦ gaussianFidelity Ω f (A g')) u c g := by
  rw [inpaintingEnergy_def, generalEnergy_def, gaussianFidelity_def, segFidelity_def]
  have h1 :
      (∫ x in (Ω : Set ImagePlane), (f x - A g x) ^ 2 * inpaintingMask Ω ∅ x) =
        ∫ x in (Ω : Set ImagePlane), (f x - A g x) ^ 2 := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hmem : x ∈ (Ω : Set ImagePlane) \ (∅ : Set ImagePlane) := ⟨hx, by simp⟩
    rw [inpaintingMask_of_mem Ω ∅ hmem, mul_one]
  have h2 :
      (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
          (g x - c i) ^ 2 * inpaintingMask Ω ∅ x * u i x) =
        ∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * u i x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hmem : x ∈ (Ω : Set ImagePlane) \ (∅ : Set ImagePlane) := ⟨hx, by simp⟩
    rw [inpaintingMask_of_mem Ω ∅ hmem, mul_one]
  rw [h1, h2]

/-- Single-channel reduction: when `N = 1`, the vector-valued inpainting model Eq. `(10)`
reduces to the scalar inpainting model Eq. `(8)`. -/
theorem vectorEnergy_one_eq_inpaintingEnergy {K : ℕ}
    (Ω : TopologicalSpace.Opens ImagePlane) (Ω' : Set ImagePlane) (μ lam : ℝ)
    (f : Fin 1 → L2Domain Ω) (A : Fin 1 → L2Domain Ω → L2Domain Ω)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → Fin 1 → ℝ) (g : Fin 1 → L2Domain Ω) :
    vectorEnergy Ω Ω' μ lam f A u c g =
      inpaintingEnergy Ω Ω' μ lam (f 0) (A 0) u (fun i ↦ c i 0) (g 0) := by
  simp [vectorEnergy_def, inpaintingEnergy_def]

/-! ### Concrete Non-Degenerate 2D Witness on the Unit Square -/

/-- The open unit square `(0, 1) × (0, 1) ⊆ ℝ²`. -/
def unitSquare : TopologicalSpace.Opens ImagePlane where
  carrier := {x : ImagePlane | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  is_open' := by
    have h0 : Continuous fun x : ImagePlane ↦ x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun x : ImagePlane ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hs1 : IsOpen {x : ImagePlane | 0 < x 0} := isOpen_lt continuous_const h0
    have hs2 : IsOpen {x : ImagePlane | x 0 < 1} := isOpen_lt h0 continuous_const
    have hs3 : IsOpen {x : ImagePlane | 0 < x 1} := isOpen_lt continuous_const h1
    have hs4 : IsOpen {x : ImagePlane | x 1 < 1} := isOpen_lt h1 continuous_const
    simpa [Set.inter_def, and_assoc] using hs1.inter (hs2.inter (hs3.inter hs4))

/-- The open unit square `(0, 1) × (0, 1)` is bounded in `ℝ²`. -/
theorem isBounded_unitSquare : Bornology.IsBounded (unitSquare : Set ImagePlane) := by
  refine (Metric.isBounded_closedBall (x := (0 : ImagePlane)) (r := 2)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx0_lo : 0 < x 0 := hx.1
  have hx0_hi : x 0 < 1 := hx.2.1
  have hx1_lo : 0 < x 1 := hx.2.2.1
  have hx1_hi : x 1 < 1 := hx.2.2.2
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg x]

/-- Concrete non-degenerate 2D witness instantiating `existsUnique_minimizer_generalEnergy`
on the unit square `Ω = (0, 1)²` with `K = 2`, `μ = 1`, `λ = 1`, identity operator, non-constant
binary disk partition on `Metric.ball (1/2, 1/2) (1/4)`, class means `c = ![0, 1]`, and Gaussian
fidelity. -/
theorem existsUnique_minimizer_unitSquare_witness (f : L2Domain unitSquare) :
    let c0 : ImagePlane := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let s : Set ImagePlane := Metric.ball c0 (1 / 4)
    let u : Fin 2 → ImagePlane → ℝ := fun i x ↦
      if i = 0 then s.indicator (1 : ImagePlane → ℝ) x
      else 1 - s.indicator (1 : ImagePlane → ℝ) x
    let c : Fin 2 → ℝ := ![0, 1]
    let A : L2Domain unitSquare →L[ℝ] L2Domain unitSquare :=
      ContinuousLinearMap.id ℝ (L2Domain unitSquare)
    ∃! gStar : L2Domain unitSquare,
      IsMinOn (generalEnergy unitSquare 1 1 (fun g ↦ gaussianFidelity unitSquare f (A g)) u c)
        Set.univ gStar := by
  intro c0 s u c A
  have hu0_eq : u 0 = s.indicator (1 : ImagePlane → ℝ) := by
    ext x
    simp [u]
  have hu1_eq : u 1 = fun x ↦ 1 - s.indicator (1 : ImagePlane → ℝ) x := by
    ext x
    simp [u]
  have hs_meas : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hind_meas : Measurable (s.indicator (1 : ImagePlane → ℝ)) :=
    measurable_const.indicator hs_meas
  have hu_meas : ∀ i : Fin 2,
      AEStronglyMeasurable (u i) (volume.restrict (unitSquare : Set ImagePlane)) :=
    Fin.forall_fin_two.mpr
      ⟨by rw [hu0_eq]; exact hind_meas.aestronglyMeasurable,
       by rw [hu1_eq]; exact (measurable_const.sub hind_meas).aestronglyMeasurable⟩
  have hu_bin : IsBinaryPartition unitSquare u := by
    rw [isBinaryPartition_iff]
    intro x _
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [hu0_eq]; by_cases hx : x ∈ s <;> simp [hx]
    · rw [hu1_eq]; by_cases hx : x ∈ s <;> simp [hx]
    · rw [Fin.sum_univ_two, hu0_eq, hu1_eq]
      ring
  have hs_perim_top :
      TauCeti.perimeter volume (⊤ : TopologicalSpace.Opens ImagePlane) s ≠ ⊤ := by
    rw [show s = Metric.ball c0 (1 / 4) from rfl,
      TauCeti.perimeter_ball (μ := volume) (c := c0) (r := 1 / 4) (by norm_num)]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) ?_
    · exact ENNReal.natCast_ne_top _
    · exact (Metric.isBounded_ball (x := (0 : ImagePlane)) (r := 1)).measure_lt_top.ne
  have hs_tv :
      TauCeti.totalVariationOn volume unitSquare (s.indicator (1 : ImagePlane → ℝ)) ≠ ⊤ := by
    rw [← TauCeti.perimeter_def]
    exact ne_top_of_le_ne_top hs_perim_top (TauCeti.perimeter_mono (μ := volume) (s := s) le_top)
  have hu_bv : ∀ i : Fin 2, TauCeti.totalVariationOn volume unitSquare (u i) ≠ ⊤ :=
    Fin.forall_fin_two.mpr
      ⟨by rw [hu0_eq]; exact hs_tv,
       by rw [hu1_eq, TauCeti.totalVariationOn_const_sub]; exact hs_tv⟩
  exact existsUnique_minimizer_generalEnergy isBounded_unitSquare zero_le_one zero_lt_one
    (convexOn_gaussianFidelity_comp unitSquare f A)
    (continuous_gaussianFidelity_comp unitSquare f A)
    hu_meas hu_bin hu_bv c

end Papers.arxiv_1405_2128

end
