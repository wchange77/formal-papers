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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.BoundedVariation.TotalVariation

/-!
# Core Definitions for the Coupled Variational Segmentation and Restoration Model

This module defines the continuous and discrete variational models, fidelity terms,
total-variation regularizers, simplex constraints, alternating minimization sequences, and
partial minimizers from Xiaohao Cai, *Variational Image Segmentation Model Coupled with Image
Restoration Achievements* (`arXiv:1405.2128v1`, Sections 2–4).
-/

public section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1405_2128

/-- The planar Euclidean space `ℝ²` carrying image domains `Ω ⊆ ℝ²`. -/
abbrev ImagePlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The Hilbert space `L²(Ω)` of square-integrable images on an open planar domain `Ω`. -/
abbrev L2Domain (Ω : TopologicalSpace.Opens ImagePlane) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set ImagePlane))

/-- Binary multiphase partition constraint from Eq. `(7)` (`VSM-IR.tex:264`):
`u_i(x) ∈ {0, 1}` and `∑ i, u_i(x) = 1` for all `x ∈ Ω`. -/
def IsBinaryPartition {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) : Prop :=
  ∀ x ∈ (Ω : Set ImagePlane), (∀ i : Fin K, u i x = 0 ∨ u i x = 1) ∧ ∑ i : Fin K, u i x = 1

/-- Unfolding characterization for `IsBinaryPartition`. -/
theorem isBinaryPartition_iff {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} :
    IsBinaryPartition Ω u ↔
      ∀ x ∈ (Ω : Set ImagePlane),
        (∀ i : Fin K, u i x = 0 ∨ u i x = 1) ∧ ∑ i : Fin K, u i x = 1 := by rfl

/-- Relaxed simplex partition constraint from Eq. `(12)` (`VSM-IR.tex:346`):
`u_i(x) ≥ 0` and `∑ i, u_i(x) = 1` for all `x ∈ Ω`. -/
def IsSimplexPartition {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) : Prop :=
  ∀ x ∈ (Ω : Set ImagePlane), (∀ i : Fin K, 0 ≤ u i x) ∧ ∑ i : Fin K, u i x = 1

/-- Unfolding characterization for `IsSimplexPartition`. -/
theorem isSimplexPartition_iff {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} :
    IsSimplexPartition Ω u ↔
      ∀ x ∈ (Ω : Set ImagePlane),
        (∀ i : Fin K, 0 ≤ u i x) ∧ ∑ i : Fin K, u i x = 1 := by rfl

/-- Every binary partition is a relaxed simplex partition. -/
theorem IsBinaryPartition.toSimplex {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} (h : IsBinaryPartition Ω u) : IsSimplexPartition Ω u := by
  intro x hx
  refine ⟨fun i ↦ ?_, (h x hx).2⟩
  rcases (h x hx).1 i with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- Piecewise-constant segmentation fidelity `Ψ(u, c, g) = ∑_i ∫_Ω (g - c_i)² u_i dx`
(`VSM-IR.tex:276–278`). -/
noncomputable def segFidelity {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) : ℝ :=
  ∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * u i x

/-- Unfolding lemma for `segFidelity`. -/
theorem segFidelity_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) :
    segFidelity Ω u c g =
      ∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * u i x := by rfl

/-- Gaussian data fidelity `Φ(f, A g) = ∫_Ω (f - A g)² dx` (`VSM-IR.tex:283`). -/
noncomputable def gaussianFidelity (Ω : TopologicalSpace.Opens ImagePlane)
    (f Ag : L2Domain Ω) : ℝ :=
  ∫ x in (Ω : Set ImagePlane), (f x - Ag x) ^ 2

/-- Unfolding lemma for `gaussianFidelity`. -/
theorem gaussianFidelity_def (Ω : TopologicalSpace.Opens ImagePlane) (f Ag : L2Domain Ω) :
    gaussianFidelity Ω f Ag = ∫ x in (Ω : Set ImagePlane), (f x - Ag x) ^ 2 := by rfl

/-- Poisson (I-divergence) data fidelity `Φ(f, A g) = ∫_Ω (A g - f log (A g)) dx`
(`VSM-IR.tex:284–285`). -/
noncomputable def poissonFidelity (Ω : TopologicalSpace.Opens ImagePlane)
    (f Ag : L2Domain Ω) : ℝ :=
  ∫ x in (Ω : Set ImagePlane), (Ag x - f x * Real.log (Ag x))

/-- Unfolding lemma for `poissonFidelity`. -/
theorem poissonFidelity_def (Ω : TopologicalSpace.Opens ImagePlane) (f Ag : L2Domain Ω) :
    poissonFidelity Ω f Ag =
      ∫ x in (Ω : Set ImagePlane), (Ag x - f x * Real.log (Ag x)) := by rfl

/-- Impulsive (`L¹`) data fidelity `Φ(f, A g) = ∫_Ω |f - A g| dx` (`VSM-IR.tex:286`). -/
noncomputable def impulsiveFidelity (Ω : TopologicalSpace.Opens ImagePlane)
    (f Ag : L2Domain Ω) : ℝ :=
  ∫ x in (Ω : Set ImagePlane), |f x - Ag x|

/-- Unfolding lemma for `impulsiveFidelity`. -/
theorem impulsiveFidelity_def (Ω : TopologicalSpace.Opens ImagePlane) (f Ag : L2Domain Ω) :
    impulsiveFidelity Ω f Ag = ∫ x in (Ω : Set ImagePlane), |f x - Ag x| := by rfl

/-- Total variation regularization `∑_i ∫_Ω |∇ u_i| dx` using `TauCeti.totalVariationOn`
(`VSM-IR.tex:263`), valued in `ℝ≥0∞` so that non-`BV(Ω)` partitions evaluate to `⊤` (`+∞`). -/
noncomputable def totalVariationSum {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin K, TauCeti.totalVariationOn volume Ω (u i)

/-- Unfolding lemma for `totalVariationSum`. -/
theorem totalVariationSum_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (u : Fin K → ImagePlane → ℝ) :
    totalVariationSum Ω u = ∑ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) := by rfl

/-- `totalVariationSum Ω u` is finite if and only if every phase `u i` has finite total
variation on `Ω`. -/
theorem totalVariationSum_ne_top_iff {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} :
    totalVariationSum Ω u ≠ ⊤ ↔ ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤ := by
  rw [totalVariationSum_def]
  have hsum : ∀ s : Finset (Fin K),
      (∑ i ∈ s, TauCeti.totalVariationOn volume Ω (u i)) ≠ ⊤ ↔
        ∀ i ∈ s, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ENNReal.add_ne_top, ih]
      simp only [Finset.mem_insert, forall_eq_or_imp]
  exact (hsum Finset.univ).trans (by simp)

/-- If some phase `u i` has infinite total variation on `Ω`, `totalVariationSum Ω u` is `⊤`. -/
theorem totalVariationSum_eq_top_of_exists {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ} {i : Fin K}
    (hi : TauCeti.totalVariationOn volume Ω (u i) = ⊤) :
    totalVariationSum Ω u = ⊤ := by
  by_contra hne
  exact absurd hi (totalVariationSum_ne_top_iff.mp hne i)

/-- When every phase `u i` has finite total variation on `Ω`, `(totalVariationSum Ω u : EReal)`
equals a nonnegative real number. -/
theorem totalVariationSum_eq_coe_of_ne_top {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ}
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤) :
    ∃ tv : ℝ, 0 ≤ tv ∧ (totalVariationSum Ω u : EReal) = (tv : EReal) := by
  have hne : totalVariationSum Ω u ≠ ⊤ := totalVariationSum_ne_top_iff.mpr hu_bv
  lift totalVariationSum Ω u to NNReal using hne with tv
  exact ⟨(tv : ℝ), tv.2, rfl⟩

/-- When every phase `u i` has finite total variation on `Ω`, `(totalVariationSum Ω u : EReal)`
equals the real coercion of `(totalVariationSum Ω u).toReal`. -/
theorem totalVariationSum_coe_toReal {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    {u : Fin K → ImagePlane → ℝ}
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤) :
    (totalVariationSum Ω u : EReal) = (((totalVariationSum Ω u).toReal : ℝ) : EReal) := by
  obtain ⟨tv, _, htv⟩ := totalVariationSum_eq_coe_of_ne_top hu_bv
  have htoReal : (totalVariationSum Ω u).toReal = tv := by
    rw [← EReal.toReal_coe_ennreal, htv, EReal.toReal_coe]
  rw [htoReal, htv]

/-- General coupled variational energy Eq. `(7)` (`VSM-IR.tex:259–266`), valued in `EReal`:
`E(u, c, g) = μ Φ(g) + λ Ψ(u, c, g) + ∑_i TV_Ω(u_i)`, evaluating to `⊤` outside `BV(Ω)`. -/
noncomputable def generalEnergy {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (μ lam : ℝ) (Φ : L2Domain Ω → ℝ) (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ)
    (g : L2Domain Ω) : EReal :=
  ((μ * Φ g + lam * segFidelity Ω u c g : ℝ) : EReal) + (totalVariationSum Ω u : EReal)

/-- Unfolding lemma for `generalEnergy`. -/
theorem generalEnergy_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (μ lam : ℝ) (Φ : L2Domain Ω → ℝ) (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ)
    (g : L2Domain Ω) :
    generalEnergy Ω μ lam Φ u c g =
      ((μ * Φ g + lam * segFidelity Ω u c g : ℝ) : EReal) +
        (totalVariationSum Ω u : EReal) := by rfl

/-- When some phase `u i` has infinite total variation on `Ω`, `generalEnergy` is `⊤`. -/
theorem generalEnergy_eq_top_of_exists {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (μ lam : ℝ) (Φ : L2Domain Ω → ℝ) {u : Fin K → ImagePlane → ℝ} (c : Fin K → ℝ)
    (g : L2Domain Ω) {i : Fin K} (hi : TauCeti.totalVariationOn volume Ω (u i) = ⊤) :
    generalEnergy Ω μ lam Φ u c g = ⊤ := by
  rw [generalEnergy_def, totalVariationSum_eq_top_of_exists hi, EReal.coe_ennreal_top,
    EReal.coe_add_top]

/-- When every phase `u i` has finite total variation on `Ω`, `generalEnergy` equals the real
energy coerced into `EReal`. -/
theorem generalEnergy_eq_coe_toReal {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (μ lam : ℝ) (Φ : L2Domain Ω → ℝ) {u : Fin K → ImagePlane → ℝ} (c : Fin K → ℝ)
    (g : L2Domain Ω) (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤) :
    generalEnergy Ω μ lam Φ u c g =
      ((μ * Φ g + lam * segFidelity Ω u c g + (totalVariationSum Ω u).toReal : ℝ) : EReal) := by
  rw [generalEnergy_def, totalVariationSum_coe_toReal hu_bv, ← EReal.coe_add]

/-- When every phase `u i` has finite total variation on `Ω`,
`(generalEnergy Ω μ lam Φ u c g).toReal` recovers the real energy sum. -/
theorem generalEnergy_toReal_eq {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (μ lam : ℝ) (Φ : L2Domain Ω → ℝ) {u : Fin K → ImagePlane → ℝ} (c : Fin K → ℝ)
    (g : L2Domain Ω) (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤) :
    (generalEnergy Ω μ lam Φ u c g).toReal =
      μ * Φ g + lam * segFidelity Ω u c g + (totalVariationSum Ω u).toReal := by
  rw [generalEnergy_eq_coe_toReal μ lam Φ c g hu_bv, EReal.toReal_coe]

/-- Inpainting mask `ω` from Eq. `(9)` (`VSM-IR.tex:318–322`): `1` on `Ω \ Ω'` and `0`
otherwise. -/
noncomputable def inpaintingMask (Ω : TopologicalSpace.Opens ImagePlane)
    (Ω' : Set ImagePlane) (x : ImagePlane) : ℝ :=
  Set.indicator ((Ω : Set ImagePlane) \ Ω') (fun _ ↦ (1 : ℝ)) x

/-- Evaluation of `inpaintingMask` on an observed pixel `x ∈ Ω \ Ω'`. -/
@[simp]
theorem inpaintingMask_of_mem (Ω : TopologicalSpace.Opens ImagePlane) (Ω' : Set ImagePlane)
    {x : ImagePlane} (hx : x ∈ (Ω : Set ImagePlane) \ Ω') :
    inpaintingMask Ω Ω' x = 1 :=
  Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ))

/-- Evaluation of `inpaintingMask` outside `Ω \ Ω'`. -/
@[simp]
theorem inpaintingMask_of_not_mem (Ω : TopologicalSpace.Opens ImagePlane) (Ω' : Set ImagePlane)
    {x : ImagePlane} (hx : x ∉ (Ω : Set ImagePlane) \ Ω') :
    inpaintingMask Ω Ω' x = 0 :=
  Set.indicator_of_notMem hx (fun _ ↦ (1 : ℝ))

/-- Inpainting coupled segmentation energy Eq. `(8)` (`VSM-IR.tex:310–314`), valued in
`EReal`. -/
noncomputable def inpaintingEnergy {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (Ω' : Set ImagePlane) (μ lam : ℝ) (f : L2Domain Ω) (A : L2Domain Ω → L2Domain Ω)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) : EReal :=
  ((μ * (∫ x in (Ω : Set ImagePlane), (f x - A g x) ^ 2 * inpaintingMask Ω Ω' x) +
      lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
        (g x - c i) ^ 2 * inpaintingMask Ω Ω' x * u i x) : ℝ) : EReal) +
    (totalVariationSum Ω u : EReal)

/-- Unfolding lemma for `inpaintingEnergy`. -/
theorem inpaintingEnergy_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (Ω' : Set ImagePlane) (μ lam : ℝ) (f : L2Domain Ω) (A : L2Domain Ω → L2Domain Ω)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) :
    inpaintingEnergy Ω Ω' μ lam f A u c g =
      ((μ * (∫ x in (Ω : Set ImagePlane), (f x - A g x) ^ 2 * inpaintingMask Ω Ω' x) +
          lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane),
            (g x - c i) ^ 2 * inpaintingMask Ω Ω' x * u i x) : ℝ) : EReal) +
        (totalVariationSum Ω u : EReal) := by rfl

/-- Vector-valued inpainting segmentation energy Eq. `(10)` (`VSM-IR.tex:328–334`), valued in
`EReal`. -/
noncomputable def vectorEnergy {K N : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (Ω' : Set ImagePlane) (μ lam : ℝ) (f : Fin N → L2Domain Ω)
    (A : Fin N → L2Domain Ω → L2Domain Ω) (u : Fin K → ImagePlane → ℝ)
    (c : Fin K → Fin N → ℝ) (g : Fin N → L2Domain Ω) : EReal :=
  ((μ * (∑ j : Fin N, ∫ x in (Ω : Set ImagePlane),
        (f j x - A j (g j) x) ^ 2 * inpaintingMask Ω Ω' x) +
      lam * (∑ i : Fin K, ∑ j : Fin N, ∫ x in (Ω : Set ImagePlane),
        (g j x - c i j) ^ 2 * inpaintingMask Ω Ω' x * u i x) : ℝ) : EReal) +
    (totalVariationSum Ω u : EReal)

/-- Unfolding lemma for `vectorEnergy`. -/
theorem vectorEnergy_def {K N : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (Ω' : Set ImagePlane) (μ lam : ℝ) (f : Fin N → L2Domain Ω)
    (A : Fin N → L2Domain Ω → L2Domain Ω) (u : Fin K → ImagePlane → ℝ)
    (c : Fin K → Fin N → ℝ) (g : Fin N → L2Domain Ω) :
    vectorEnergy Ω Ω' μ lam f A u c g =
      ((μ * (∑ j : Fin N, ∫ x in (Ω : Set ImagePlane),
            (f j x - A j (g j) x) ^ 2 * inpaintingMask Ω Ω' x) +
          lam * (∑ i : Fin K, ∑ j : Fin N, ∫ x in (Ω : Set ImagePlane),
            (g j x - c i j) ^ 2 * inpaintingMask Ω Ω' x * u i x) : ℝ) : EReal) +
        (totalVariationSum Ω u : EReal) := by rfl

/-- Continuous relaxed variational model Eq. `(11)` (`VSM-IR.tex:342–345`), valued in
`EReal`. -/
noncomputable def relaxedEnergy {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (μ lam : ℝ) (Φ : L2Domain Ω → ℝ)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) : EReal :=
  ((μ * Φ g +
      lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * ω x * u i x) : ℝ) :
    EReal) + (totalVariationSum Ω u : EReal)

/-- Unfolding lemma for `relaxedEnergy`. -/
theorem relaxedEnergy_def {K : ℕ} (Ω : TopologicalSpace.Opens ImagePlane)
    (ω : ImagePlane → ℝ) (μ lam : ℝ) (Φ : L2Domain Ω → ℝ)
    (u : Fin K → ImagePlane → ℝ) (c : Fin K → ℝ) (g : L2Domain Ω) :
    relaxedEnergy Ω ω μ lam Φ u c g =
      ((μ * Φ g +
          lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * ω x * u i x) :
            ℝ) : EReal) + (totalVariationSum Ω u : EReal) := by rfl

/-- When some phase `u i` has infinite total variation on `Ω`, `relaxedEnergy` is `⊤`. -/
theorem relaxedEnergy_eq_top_of_exists {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (ω : ImagePlane → ℝ) (μ lam : ℝ) (Φ : L2Domain Ω → ℝ)
    {u : Fin K → ImagePlane → ℝ} (c : Fin K → ℝ) (g : L2Domain Ω)
    {i : Fin K} (hi : TauCeti.totalVariationOn volume Ω (u i) = ⊤) :
    relaxedEnergy Ω ω μ lam Φ u c g = ⊤ := by
  rw [relaxedEnergy_def, totalVariationSum_eq_top_of_exists hi, EReal.coe_ennreal_top,
    EReal.coe_add_top]

/-- When every phase `u i` has finite total variation on `Ω`, `relaxedEnergy` equals the real
energy coerced into `EReal`. -/
theorem relaxedEnergy_eq_coe_toReal {K : ℕ} {Ω : TopologicalSpace.Opens ImagePlane}
    (ω : ImagePlane → ℝ) (μ lam : ℝ) (Φ : L2Domain Ω → ℝ)
    {u : Fin K → ImagePlane → ℝ} (c : Fin K → ℝ) (g : L2Domain Ω)
    (hu_bv : ∀ i : Fin K, TauCeti.totalVariationOn volume Ω (u i) ≠ ⊤) :
    relaxedEnergy Ω ω μ lam Φ u c g =
      ((μ * Φ g +
          lam * (∑ i : Fin K, ∫ x in (Ω : Set ImagePlane), (g x - c i) ^ 2 * ω x * u i x) +
          (totalVariationSum Ω u).toReal : ℝ) : EReal) := by
  rw [relaxedEnergy_def, totalVariationSum_coe_toReal hu_bv, ← EReal.coe_add]

/-! ### Discrete Finite-Dimensional Formulation (Sections 3–4) -/

/-- The standard probability simplex `S = {y ∈ ℝ^K | ∑_i y_i = 1, y_i ≥ 0}`
(`VSM-IR.tex:399`). -/
def simplexSet (K : ℕ) : Set (Fin K → ℝ) :=
  {y : Fin K → ℝ | (∀ i : Fin K, 0 ≤ y i) ∧ ∑ i : Fin K, y i = 1}

/-- Membership characterization for `simplexSet`. -/
theorem mem_simplexSet_iff {K : ℕ} {y : Fin K → ℝ} :
    y ∈ simplexSet K ↔ (∀ i : Fin K, 0 ≤ y i) ∧ ∑ i : Fin K, y i = 1 := by rfl

/-- Discrete simplex constraint set for multiphase labeling `u : Fin K → Fin N → ℝ`
(`VSM-IR.tex:346, 385`). -/
def discreteSimplex (K N : ℕ) : Set (Fin K → Fin N → ℝ) :=
  {u | (∀ i j, 0 ≤ u i j) ∧ ∀ j : Fin N, ∑ i : Fin K, u i j = 1}

/-- Membership characterization for `discreteSimplex`. -/
theorem mem_discreteSimplex_iff {K N : ℕ} {u : Fin K → Fin N → ℝ} :
    u ∈ discreteSimplex K N ↔
      (∀ i j, 0 ≤ u i j) ∧ ∀ j : Fin N, ∑ i : Fin K, u i j = 1 := by rfl

/-- Indicator function `ι_S : ℝ^K → EReal` of the probability simplex `S`
(`VSM-IR.tex:392–398`). -/
noncomputable def simplexIndicator (K : ℕ) (y : Fin K → ℝ) : EReal := by
  classical
  exact if y ∈ simplexSet K then 0 else ⊤

/-- Value of `simplexIndicator` on `simplexSet K`. -/
@[simp]
theorem simplexIndicator_of_mem {K : ℕ} {y : Fin K → ℝ} (hy : y ∈ simplexSet K) :
    simplexIndicator K y = 0 := by
  classical
  simp [simplexIndicator, hy]

/-- Value of `simplexIndicator` outside `simplexSet K`. -/
@[simp]
theorem simplexIndicator_of_not_mem {K : ℕ} {y : Fin K → ℝ} (hy : y ∉ simplexSet K) :
    simplexIndicator K y = ⊤ := by
  classical
  simp [simplexIndicator, hy]

/-- Discrete anisotropic total variation `∑_i ‖D u_i‖₁` for a linear discrete gradient
operator `D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)`. -/
def discreteTV {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (u : Fin K → Fin N → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ e : Fin M, |D (u i) e|

/-- Unfolding lemma for `discreteTV`. -/
theorem discreteTV_def {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (u : Fin K → Fin N → ℝ) :
    discreteTV D u = ∑ i : Fin K, ∑ e : Fin M, |D (u i) e| := by rfl

/-- Discrete segmentation fidelity `∑_i ∑_j (g_j - c_i)² ω_j u_{i,j}`. -/
def discreteSegFidelity {K N : ℕ} (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ)
    (c : Fin K → ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j

/-- Unfolding lemma for `discreteSegFidelity`. -/
theorem discreteSegFidelity_def {K N : ℕ} (ω : Fin N → ℝ) (u : Fin K → Fin N → ℝ)
    (c : Fin K → ℝ) (g : Fin N → ℝ) :
    discreteSegFidelity ω u c g =
      ∑ i : Fin K, ∑ j : Fin N, (g j - c i) ^ 2 * ω j * u i j := by rfl

/-- Discrete relaxed coupled segmentation energy corresponding to Eq. `(11)`
(`VSM-IR.tex:342–345, 514–521`). -/
def discreteEnergy {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ)
    (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) (g : Fin N → ℝ) : ℝ :=
  μ * Φ g + lam * discreteSegFidelity ω u c g + discreteTV D u

/-- Unfolding lemma for `discreteEnergy`. -/
theorem discreteEnergy_def {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ)
    (u : Fin K → Fin N → ℝ) (c : Fin K → ℝ) (g : Fin N → ℝ) :
    discreteEnergy D μ lam Φ ω u c g =
      μ * Φ g + lam * discreteSegFidelity ω u c g + discreteTV D u := by rfl

/-- ADMM objective from Eq. `(15)` (`VSM-IR.tex:387–390`):
`λ ⟨v, s⟩ + ‖d‖₁ + ∑_j ι_S(u(j))`. -/
noncomputable def admmObjective {K N M : ℕ} (lam : ℝ) (s : Fin K → Fin N → ℝ)
    (v : Fin K → Fin N → ℝ) (d : Fin K → Fin M → ℝ) (u : Fin K → Fin N → ℝ) : EReal :=
  ((lam * (∑ i : Fin K, ∑ j : Fin N, v i j * s i j) +
      ∑ i : Fin K, ∑ e : Fin M, |d i e| : ℝ) : EReal) +
    ∑ j : Fin N, simplexIndicator K (fun i ↦ u i j)

/-- Unfolding lemma for `admmObjective`. -/
theorem admmObjective_def {K N M : ℕ} (lam : ℝ) (s : Fin K → Fin N → ℝ)
    (v : Fin K → Fin N → ℝ) (d : Fin K → Fin M → ℝ) (u : Fin K → Fin N → ℝ) :
    admmObjective lam s v d u =
      ((lam * (∑ i : Fin K, ∑ j : Fin N, v i j * s i j) +
          ∑ i : Fin K, ∑ e : Fin M, |d i e| : ℝ) : EReal) +
        ∑ j : Fin N, simplexIndicator K (fun i ↦ u i j) := by rfl

/-- Discrete segmentation extraction rule Eq. `(17)` (`VSM-IR.tex:412–415`):
`Ω_i = {j | u_i(j) = max_l u_l(j)}`. -/
def extractSegment {K N : ℕ} (u : Fin K → Fin N → ℝ) (i : Fin K) : Set (Fin N) :=
  {j : Fin N | ∀ l : Fin K, u l j ≤ u i j}

/-- Membership characterization for `extractSegment`. -/
theorem mem_extractSegment_iff {K N : ℕ} {u : Fin K → Fin N → ℝ} {i : Fin K} {j : Fin N} :
    j ∈ extractSegment u i ↔ ∀ l : Fin K, u l j ≤ u i j := by rfl

/-- Concrete 1D forward-difference discrete gradient on `Fin N` (`(D v)_j = v_{j+1} - v_j`
for `j + 1 < N` and `0` on the boundary), used for discrete total variation witnesses. -/
def forwardDiff1D (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v j := if h : j.1 + 1 < N then v ⟨j.1 + 1, h⟩ - v j else 0
  map_add' v w := by
    ext j
    by_cases h : j.1 + 1 < N
    · simp only [Pi.add_apply, h, ↓reduceDIte]; ring
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]
  map_smul' a v := by
    ext j
    by_cases h : j.1 + 1 < N
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceDIte]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceDIte, mul_zero]

/-- Evaluation lemma for `forwardDiff1D`. -/
theorem forwardDiff1D_apply {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    forwardDiff1D N v j = if h : j.1 + 1 < N then v ⟨j.1 + 1, h⟩ - v j else 0 := by rfl

/-! ### Abstract Three-Block Alternating Minimization (Section 4) -/

/-- A sequence `(x^(k), y^(k), z^(k))` generated by the three-block alternating minimization
iteration Eq. `(18)` (`VSM-IR.tex:458–464`):
`x^(k) ∈ argmin_{x ∈ X} E(x, y^(k), z^(k))`,
`z^(k+1) ∈ argmin_{z ∈ Z} E(x^(k), y^(k), z)`,
`y^(k+1) ∈ argmin_{y ∈ Y} E(x^(k), y, z^(k+1))`. -/
structure IsThreeBlockAMSeq {α β γ : Type*} (E : α → β → γ → ℝ)
    (X : Set α) (Y : Set β) (Z : Set γ)
    (x : ℕ → α) (y : ℕ → β) (z : ℕ → γ) : Prop where
  /-- All `x`-iterates lie in `X`. -/
  mem_x : ∀ k, x k ∈ X
  /-- All `y`-iterates lie in `Y`. -/
  mem_y : ∀ k, y k ∈ Y
  /-- All `z`-iterates lie in `Z`. -/
  mem_z : ∀ k, z k ∈ Z
  /-- `x^(k)` minimizes `E(·, y^(k), z^(k))` over `X`. -/
  min_x : ∀ k, IsMinOn (fun x' ↦ E x' (y k) (z k)) X (x k)
  /-- `z^(k+1)` minimizes `E(x^(k), y^(k), ·)` over `Z`. -/
  min_z : ∀ k, IsMinOn (fun z' ↦ E (x k) (y k) z') Z (z (k + 1))
  /-- `y^(k+1)` minimizes `E(x^(k), ·, z^(k+1))` over `Y`. -/
  min_y : ∀ k, IsMinOn (fun y' ↦ E (x k) y' (z (k + 1))) Y (y (k + 1))

/-- Partial minimizer predicate Eq. `(19)` (`VSM-IR.tex:496–503`). -/
def IsPartialMinimizer {α β γ : Type*} (E : α → β → γ → ℝ)
    (X : Set α) (Y : Set β) (Z : Set γ) (xStar : α) (yStar : β) (zStar : γ) : Prop :=
  xStar ∈ X ∧ yStar ∈ Y ∧ zStar ∈ Z ∧
    IsMinOn (fun x ↦ E x yStar zStar) X xStar ∧
    IsMinOn (fun y ↦ E xStar y zStar) Y yStar ∧
    IsMinOn (fun z ↦ E xStar yStar z) Z zStar

/-- Unfolding characterization for `IsPartialMinimizer`. -/
theorem isPartialMinimizer_iff {α β γ : Type*} {E : α → β → γ → ℝ}
    {X : Set α} {Y : Set β} {Z : Set γ} {xStar : α} {yStar : β} {zStar : γ} :
    IsPartialMinimizer E X Y Z xStar yStar zStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧ zStar ∈ Z ∧
        (∀ x ∈ X, E xStar yStar zStar ≤ E x yStar zStar) ∧
        (∀ y ∈ Y, E xStar yStar zStar ≤ E xStar y zStar) ∧
        (∀ z ∈ Z, E xStar yStar zStar ≤ E xStar yStar z) := by
  simp [IsPartialMinimizer, isMinOn_iff]

/-- A sequence `(u^(k), c^(k), g^(k))` generated by Algorithm 1 (`alg:solve_our_model`,
`VSM-IR.tex:421–436`) on the discrete model Eq. `(11)` with `u^(k) ∈ discreteSimplex K N`,
`c^(k) ∈ Cset`, and `g^(k) ∈ ℝ^N`:
`g^(k+1) ∈ argmin_g E(u^(k), c^(k), g)`,
`c^(k+1) ∈ argmin_{c ∈ Cset} E(u^(k), c, g^(k+1))`,
`u^(k+1) ∈ argmin_{u ∈ discreteSimplex} E(u, c^(k+1), g^(k+1))`. -/
structure IsAMAlgSeq {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ) (Cset : Set (Fin K → ℝ))
    (u : ℕ → Fin K → Fin N → ℝ) (c : ℕ → Fin K → ℝ) (g : ℕ → Fin N → ℝ) : Prop where
  /-- All `u`-iterates lie in the discrete simplex. -/
  mem_u : ∀ k, u k ∈ discreteSimplex K N
  /-- All `c`-iterates lie in `Cset`. -/
  mem_c : ∀ k, c k ∈ Cset
  /-- `g^(k+1)` minimizes the energy in `g` for fixed `(u^(k), c^(k))`. -/
  min_g : ∀ k, IsMinOn (fun g' ↦ discreteEnergy D μ lam Φ ω (u k) (c k) g') Set.univ (g (k + 1))
  /-- `c^(k+1)` minimizes the energy in `c` over `Cset` for fixed `(u^(k), g^(k+1))`. -/
  min_c : ∀ k,
    IsMinOn (fun c' ↦ discreteEnergy D μ lam Φ ω (u k) c' (g (k + 1))) Cset (c (k + 1))
  /-- `u^(k+1)` minimizes the energy in `u` over the simplex for fixed `(c^(k+1), g^(k+1))`. -/
  min_u : ∀ k,
    IsMinOn (fun u' ↦ discreteEnergy D μ lam Φ ω u' (c (k + 1)) (g (k + 1)))
      (discreteSimplex K N) (u (k + 1))

/-- The set `𝒪` of partial minimizers of the discrete model Eq. `(11)` (`VSM-IR.tex:509–510`). -/
def discretePartialMinimizers {K N M : ℕ} (D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (μ lam : ℝ) (Φ : (Fin N → ℝ) → ℝ) (ω : Fin N → ℝ) (Cset : Set (Fin K → ℝ)) :
    Set ((Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ)) :=
  {p | IsPartialMinimizer (discreteEnergy D μ lam Φ ω)
      (discreteSimplex K N) Cset Set.univ p.1 p.2.1 p.2.2}

/-- Membership characterization for `discretePartialMinimizers`. -/
@[simp]
theorem mem_discretePartialMinimizers_iff {K N M : ℕ}
    {D : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {μ lam : ℝ} {Φ : (Fin N → ℝ) → ℝ}
    {ω : Fin N → ℝ} {Cset : Set (Fin K → ℝ)}
    {p : (Fin K → Fin N → ℝ) × (Fin K → ℝ) × (Fin N → ℝ)} :
    p ∈ discretePartialMinimizers D μ lam Φ ω Cset ↔
      IsPartialMinimizer (discreteEnergy D μ lam Φ ω)
        (discreteSimplex K N) Cset Set.univ p.1 p.2.1 p.2.2 := by rfl

end Papers.arxiv_1405_2128

end
