module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v1),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Monoid

/-!
# Variational Multichannel Multiphase Segmentation Model

This module formalizes the variational multichannel multiphase segmentation model of Gruber,
Schwab, Court, Gizewski, and Haltmeier under standard Lean axioms.

Let `Ω` be a nonempty open subset of a finite-dimensional real inner product space `E` (in
particular, `ImageDomain2D` for planar images in `ℝ²`) equipped with Lebesgue volume. Given `K`
essentially bounded lifted feature maps `φ : Fin K → L^∞(Ω)` (`FeatureMaps E Ω K`) and a `K`-tuple
of bounded-variation phase-field functions `u : Fin K → BV(Ω)`:

* The background component `u₀ = 1 - ∑ k, u_k` (`bgComponent`) and the extended `(K + 1)`-tuple
  `extendedComponent` induce the disjoint open-domain partition regions
  `Σ_k = {x ∈ Ω | ∀ j ≠ k, u_j(x) < u_k(x)}` (`partitionRegion`).
* The admissible set `admissibleSet Ω K` consists of tuples `u ∈ BV(Ω)^K` satisfying `0 ≤ u_k`
  almost everywhere on `Ω` and `∑ k, u_k ≤ 1` almost everywhere on `Ω`. It contains `0`, is
  convex, and is closed under componentwise `L¹(Ω)` convergence.
* For `λ : ℝ`, the reduced energy `reducedEnergy Ω φ lam u` is
  `λ ∑ k |Du_k|(Ω) + inf_{a, b} D_φ(u, a, b)` on `admissibleSet Ω K` and `⊤` outside it, where
  `D_φ(u, a, b)` (`fidelityTerm`) is the multichannel Chan–Vese fidelity functional.
* On finite-volume domains (`volume Ω ≠ ⊤`), the exact set of global minimisers
  `fidelityMinimizerSet hΩ u φ` of `(a, b) ↦ D_φ(u, a, b)` is the Cartesian product of the
  1-dimensional minimiser sets `fidelityMinSet1D`, with canonical representative
  `canonicalFidelityMinimizer hΩ u φ`.

## Main declarations

* `Papers.arxiv_2302_02214.ImageDomain2D` and `Papers.arxiv_2302_02214.FeatureMaps`:
  planar image domains and `L^∞(Ω)` feature-map tuples.
* `Papers.arxiv_2302_02214.bgComponent`, `Papers.arxiv_2302_02214.extendedComponent`, and
  `Papers.arxiv_2302_02214.partitionRegion`: the `(K + 1)`-phase partition of `Ω`.
* `Papers.arxiv_2302_02214.admissibleSet` and `Papers.arxiv_2302_02214.oneSubBV`:
  the simplex-constrained `BV(Ω)^K` admissible set and complement operation.
* `Papers.arxiv_2302_02214.fidelityTerm`, `Papers.arxiv_2302_02214.tvRegularizer`,
  `Papers.arxiv_2302_02214.tvRegularizerReal`, `Papers.arxiv_2302_02214.fidelityInf`, and
  `Papers.arxiv_2302_02214.reducedEnergy`: the variational segmentation energy.
* `Papers.arxiv_2302_02214.fidelityMinSet1D`,
  `Papers.arxiv_2302_02214.fidelityMinimizerSet`,
  `Papers.arxiv_2302_02214.canonicalFidelityMinimizer`, and
  `Papers.arxiv_2302_02214.mem_fidelityMinimizerSet_iff_isMinOn`: exact closed-form
  characterisation of the fidelity minimisers.

## Source correspondence

Formalizes the variational multichannel multiphase segmentation model, admissible set, reduced
energy functional, and closed-form fidelity minimiser set from Section 2 (`arXiv:2302.02214v1`).

## References

* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *Variational multichannel multiclass
  segmentation using unsupervised lifting with CNNs*, arXiv:2302.02214v1 (2023).
* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *Joint image decomposition and
  segmentation using a variational model*, 2022.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal Topology

/-! ### Domains and Feature Maps -/

/-- A planar open image domain `Ω ⊆ ℝ²`. -/
abbrev ImageDomain2D : Type :=
  TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))

/-- A `K`-tuple of essentially bounded lifted feature maps `φ₁, …, φ_K ∈ L^∞(Ω)`. -/
abbrev FeatureMaps (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E) (K : ℕ) : Type _ :=
  Fin K → MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))

section Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
  {Ω : TopologicalSpace.Opens E} {K : ℕ}

/-! ### Partition Regions -/

/-- The background phase-field component `u₀(x) = 1 - ∑ k, u_k(x)`. -/
def bgComponent (u : Fin K → TauCeti.BV volume Ω) (x : E) : ℝ :=
  1 - ∑ k : Fin K, u k x

/-- The defining formula for `bgComponent`. -/
theorem bgComponent_def (u : Fin K → TauCeti.BV volume Ω) (x : E) :
    bgComponent u x = 1 - ∑ k : Fin K, u k x :=
  rfl

/-- The extended `(K + 1)`-tuple of phase-field functions `(u₀, u₁, …, u_K)` with
`u₀ = 1 - ∑ k, u_k`. -/
def extendedComponent (u : Fin K → TauCeti.BV volume Ω) : Fin (K + 1) → E → ℝ :=
  Fin.cons (bgComponent u) (fun k x => u k x)

/-- The `0`-th extended component is the background component. -/
@[simp]
theorem extendedComponent_zero (u : Fin K → TauCeti.BV volume Ω) :
    extendedComponent u 0 = bgComponent u :=
  rfl

/-- The `(k + 1)`-th extended component is `u_k`. -/
@[simp]
theorem extendedComponent_succ (u : Fin K → TauCeti.BV volume Ω) (k : Fin K) :
    extendedComponent u k.succ = fun x => u k x :=
  rfl

/-- The `k`-th partition region `Σ_k = {x ∈ Ω | ∀ j ≠ k, u_j(x) < u_k(x)}` for `k : Fin (K + 1)`. -/
def partitionRegion (Ω : TopologicalSpace.Opens E) {K : ℕ}
    (u : Fin K → TauCeti.BV volume Ω) (k : Fin (K + 1)) : Set E :=
  {x ∈ (Ω : Set E) | ∀ j : Fin (K + 1), j ≠ k →
    extendedComponent u j x < extendedComponent u k x}

/-- The defining set comprehension for `partitionRegion`. -/
theorem partitionRegion_def (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω)
    (k : Fin (K + 1)) :
    partitionRegion Ω u k = {x ∈ (Ω : Set E) | ∀ j : Fin (K + 1), j ≠ k →
      extendedComponent u j x < extendedComponent u k x} :=
  rfl

/-- Membership characterisation for `partitionRegion`. -/
@[simp]
theorem mem_partitionRegion_iff (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω)
    (k : Fin (K + 1)) (x : E) :
    x ∈ partitionRegion Ω u k ↔ x ∈ (Ω : Set E) ∧
      ∀ j : Fin (K + 1), j ≠ k → extendedComponent u j x < extendedComponent u k x :=
  Iff.rfl

/-- Every partition region `Σ_k` is a subset of `Ω`. -/
theorem partitionRegion_subset (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω)
    (k : Fin (K + 1)) :
    partitionRegion Ω u k ⊆ (Ω : Set E) :=
  fun _ hx => hx.1

/-- Distinct partition regions `Σ_j` and `Σ_k` (`j ≠ k`) are pairwise disjoint. -/
theorem pairwise_disjoint_partitionRegion (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω) :
    Pairwise fun j k : Fin (K + 1) => Disjoint (partitionRegion Ω u j) (partitionRegion Ω u k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  exact lt_asymm (hxj.2 k hjk.symm) (hxk.2 j hjk)

/-- If `x ∈ Ω` satisfies `0 ≤ u_j(x)` for all `j`, `∑ j, u_j(x) ≤ 1`, and `1 / 2 < u_k(x)`, then
`x` lies in the foreground partition region `Σ_{k+1}`. -/
theorem mem_partitionRegion_succ_of_half_lt (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω) {x : E} (hx : x ∈ (Ω : Set E))
    (hnonneg : ∀ j : Fin K, 0 ≤ u j x) (hsum : ∑ j : Fin K, u j x ≤ 1)
    {k : Fin K} (hk : (1 : ℝ) / 2 < u k x) :
    x ∈ partitionRegion Ω u k.succ := by
  refine ⟨hx, fun j hj => ?_⟩
  cases j using Fin.cases with
  | zero =>
    change 1 - ∑ m : Fin K, u m x < u k x
    have hle : u k x ≤ ∑ m : Fin K, u m x :=
      Finset.single_le_sum (fun m _ => hnonneg m) (Finset.mem_univ k)
    linarith
  | succ i =>
    have hik : i ≠ k := fun h => hj (congrArg Fin.succ h)
    change u i x < u k x
    have hadd : u i x + u k x ≤ ∑ m : Fin K, u m x :=
      Finset.add_le_sum (fun m _ => hnonneg m) (Finset.mem_univ i) (Finset.mem_univ k) hik
    linarith

/-- If `x ∈ Ω` satisfies `0 ≤ u_j(x)` for all `j` and `∑ j, u_j(x) < 1 / 2`, then `x` lies in
the background partition region `Σ₀`. -/
theorem mem_partitionRegion_zero_of_sum_lt (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω) {x : E} (hx : x ∈ (Ω : Set E))
    (hnonneg : ∀ j : Fin K, 0 ≤ u j x) (hsum : ∑ j : Fin K, u j x < (1 : ℝ) / 2) :
    x ∈ partitionRegion Ω u 0 := by
  refine ⟨hx, fun j hj => ?_⟩
  cases j using Fin.cases with
  | zero => exact absurd rfl hj
  | succ i =>
    change u i x < 1 - ∑ m : Fin K, u m x
    have hle : u i x ≤ ∑ m : Fin K, u m x :=
      Finset.single_le_sum (fun m _ => hnonneg m) (Finset.mem_univ i)
    linarith

/-- When the maximum among `(u₀(x), u₁(x), …, u_K(x))` is uniquely attained at every `x ∈ Ω`,
the partition regions `Σ_k` cover `Ω`. -/
theorem iUnion_partitionRegion_eq_of_unique_max (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω)
    (hmax : ∀ x ∈ (Ω : Set E), ∃! k : Fin (K + 1),
      ∀ j : Fin (K + 1), extendedComponent u j x ≤ extendedComponent u k x) :
    (⋃ k : Fin (K + 1), partitionRegion Ω u k) = (Ω : Set E) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => partitionRegion_subset Ω u k) ?_
  intro x hx
  obtain ⟨k, hk_max, hk_uniq⟩ := hmax x hx
  refine Set.mem_iUnion.2 ⟨k, hx, fun j hjk => ?_⟩
  refine lt_of_le_of_ne (hk_max j) fun heq => hjk (hk_uniq j fun i => ?_)
  exact (hk_max i).trans_eq heq.symm

/-- When `(u₁(x), …, u_K(x))` takes binary values in `{0, 1}` with sum at most `1` on `Ω`,
the partition regions `Σ_k` cover `Ω`. -/
theorem iUnion_partitionRegion_eq_of_binary_partition (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω)
    (hbin : ∀ x ∈ (Ω : Set E),
      (∀ k : Fin K, u k x = 0 ∨ u k x = 1) ∧ ∑ k : Fin K, u k x ≤ 1) :
    (⋃ k : Fin (K + 1), partitionRegion Ω u k) = (Ω : Set E) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => partitionRegion_subset Ω u k) ?_
  intro x hx
  obtain ⟨h01, hsum⟩ := hbin x hx
  have hnonneg : ∀ j : Fin K, 0 ≤ u j x := fun j => by
    rcases h01 j with h | h <;> linarith
  by_cases hex : ∃ k : Fin K, u k x = 1
  · obtain ⟨k, hk⟩ := hex
    have hk' : (1 : ℝ) / 2 < u k x := by linarith
    exact Set.mem_iUnion.2 ⟨k.succ, mem_partitionRegion_succ_of_half_lt Ω u hx hnonneg hsum hk'⟩
  · have hzero : ∀ k : Fin K, u k x = 0 := fun k =>
      (h01 k).resolve_right fun hk => hex ⟨k, hk⟩
    have hsum' : ∑ k : Fin K, u k x < (1 : ℝ) / 2 := by simp [hzero]
    exact Set.mem_iUnion.2 ⟨0, mem_partitionRegion_zero_of_sum_lt Ω u hx hnonneg hsum'⟩

/-! ### Admissible Set and Complement Operation -/

/-- The admissible set `𝔸 = {u ∈ BV(Ω)^K | u ≥ 0 a.e. on Ω ∧ ∑ k, u_k ≤ 1 a.e. on Ω}`. -/
def admissibleSet (Ω : TopologicalSpace.Opens E) (K : ℕ) :
    Set (Fin K → TauCeti.BV volume Ω) :=
  {u | (∀ k : Fin K, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set E), ∑ k : Fin K, u k x ≤ 1}

/-- The defining predicate for `admissibleSet`. -/
theorem admissibleSet_def (Ω : TopologicalSpace.Opens E) (K : ℕ) :
    admissibleSet Ω K =
      {u : Fin K → TauCeti.BV volume Ω |
        (∀ k : Fin K, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x) ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set E), ∑ k : Fin K, u k x ≤ 1} :=
  rfl

/-- Membership characterisation for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff (Ω : TopologicalSpace.Opens E) (K : ℕ)
    (u : Fin K → TauCeti.BV volume Ω) :
    u ∈ admissibleSet Ω K ↔
      (∀ k : Fin K, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set E), ∑ k : Fin K, u k x ≤ 1 :=
  Iff.rfl

/-- On an open set `Ω` of finite volume, `1 - u` belongs to `BV(Ω)` whenever `u ∈ BV(Ω)`. -/
def oneSubBV {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    (u : TauCeti.BV volume Ω) : TauCeti.BV volume Ω :=
  TauCeti.BV.ofFunction (fun x => 1 - u x) <|
    TauCeti.memBV_iff.mpr
      ⟨by
        have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ.lt_top⟩
        exact (integrable_const (1 : ℝ)).sub u.integrableOn, by
        rw [TauCeti.totalVariationOn_const_sub]
        exact u.totalVariationOn_lt_top⟩

/-- The representative of `oneSubBV hΩ u` agrees almost everywhere on `Ω` with `1 - u`. -/
theorem coeFn_oneSubBV (hΩ : volume (Ω : Set E) ≠ ⊤) (u : TauCeti.BV volume Ω) :
    (oneSubBV hΩ u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x => 1 - u x :=
  TauCeti.BV.coeFn_ofFunction (fun x => 1 - u x) _

/-- Taking `1 - u` preserves total variation on `Ω`. -/
@[simp]
theorem totalVariationOn_oneSubBV (hΩ : volume (Ω : Set E) ≠ ⊤) (u : TauCeti.BV volume Ω) :
    TauCeti.totalVariationOn volume Ω (oneSubBV hΩ u) = TauCeti.totalVariationOn volume Ω u := by
  rw [oneSubBV, TauCeti.BV.totalVariationOn_ofFunction, TauCeti.totalVariationOn_const_sub]

/-- Applying `oneSubBV` twice recovers `u`. -/
@[simp]
theorem oneSubBV_oneSubBV (hΩ : volume (Ω : Set E) ≠ ⊤) (u : TauCeti.BV volume Ω) :
    oneSubBV hΩ (oneSubBV hΩ u) = u := by
  ext
  filter_upwards [coeFn_oneSubBV hΩ (oneSubBV hΩ u), coeFn_oneSubBV hΩ u] with x hx1 hx2
  rw [hx1, hx2, sub_sub_cancel]

/-- The zero tuple belongs to `admissibleSet Ω K`. -/
theorem zero_mem_admissibleSet (Ω : TopologicalSpace.Opens E) (K : ℕ) :
    (0 : Fin K → TauCeti.BV volume Ω) ∈ admissibleSet Ω K := by
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
    change 0 ≤ (0 : TauCeti.BV volume Ω) x
    rw [hx, Pi.zero_apply]
  · have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ k : Fin K,
        ((0 : Fin K → TauCeti.BV volume Ω) k : E → ℝ) x = 0 :=
      ae_all_iff.mpr fun k => TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)
    filter_upwards [hall] with x hx
    simp only [hx, Finset.sum_const_zero, zero_le_one]

/-- The admissible set `admissibleSet Ω K` is convex. -/
theorem convex_admissibleSet (Ω : TopologicalSpace.Opens E) (K : ℕ) :
    Convex ℝ (admissibleSet Ω K) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [TauCeti.BV.coeFn_add (a • u k) (b • v k),
      TauCeti.BV.coeFn_smul a (u k), TauCeti.BV.coeFn_smul b (v k),
      hu.1 k, hv.1 k] with x hadd hsm1 hsm2 huk hvk
    change 0 ≤ (a • u k + b • v k : TauCeti.BV volume Ω) x
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha huk) (mul_nonneg hb hvk)
  · have hadd : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ k : Fin K,
        ((a • u + b • v) k : E → ℝ) x = a * u k x + b * v k x := by
      refine ae_all_iff.mpr fun k => ?_
      filter_upwards [TauCeti.BV.coeFn_add (a • u k) (b • v k),
        TauCeti.BV.coeFn_smul a (u k), TauCeti.BV.coeFn_smul b (v k)] with x h1 h2 h3
      change (a • u k + b • v k : TauCeti.BV volume Ω) x = a * u k x + b * v k x
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [hadd, hu.2, hv.2] with x hx hsu hsv
    have hsum_eq : (∑ k : Fin K, ((a • u + b • v) k : E → ℝ) x) =
        a * (∑ k : Fin K, u k x) + b * (∑ k : Fin K, v k x) := by
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq]
    nlinarith

/-- Every component of an admissible tuple is nonnegative almost everywhere on `Ω`. -/
theorem ae_nonneg_of_mem_admissibleSet {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x :=
  hu.1 k

/-- Every component of an admissible tuple is bounded above by `1` almost everywhere on `Ω`. -/
theorem ae_le_one_of_mem_admissibleSet {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), u k x ≤ 1 := by
  filter_upwards [ae_all_iff.mpr hu.1, hu.2] with x hnonneg hsum
  exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ k)).trans hsum

/-- For an admissible tuple `u`, `0 ≤ 1 - u_k` almost everywhere on `Ω`. -/
theorem ae_one_sub_nonneg_of_mem_admissibleSet {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ 1 - u k x := by
  filter_upwards [ae_le_one_of_mem_admissibleSet hu k] with x hx
  exact sub_nonneg.mpr hx

/-- Every component of an admissible tuple is integrable on `Ω`. -/
theorem integrableOn_of_mem_admissibleSet {u : Fin K → TauCeti.BV volume Ω}
    (_hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    IntegrableOn (u k : E → ℝ) Ω volume :=
  (u k).integrableOn

/-- On a finite-volume open set `Ω`, `1 - u_k` is integrable on `Ω` for every admissible `u`. -/
theorem integrableOn_one_sub_of_mem_admissibleSet (hΩ : volume (Ω : Set E) ≠ ⊤)
    {u : Fin K → TauCeti.BV volume Ω} (_hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    IntegrableOn (fun x => 1 - u k x) Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ.lt_top⟩
  exact (integrable_const (1 : ℝ)).sub (u k).integrableOn

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [OpensMeasurableSpace E] in
private theorem ae_nonneg_of_tendsto_L1_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : Measure E} {f : ι → E →₁[μ] ℝ} {g : E →₁[μ] ℝ} {c : ℝ}
    (hf : ∀ᶠ i in l, ∀ᵐ x ∂μ, f i x ≤ c) (htend : Tendsto f l (𝓝 g)) :
    ∀ᵐ x ∂μ, g x ≤ c := by
  let posPart : ℝ → ℝ := fun t => max (t - c) 0
  have hmeas : AEStronglyMeasurable (fun x => posPart (g x)) μ :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable g)
  have hbound : ∀ᶠ i in l, ∫⁻ x, ‖posPart (g x)‖ₑ ∂μ ≤ edist (f i) g := by
    filter_upwards [hf] with i hfi
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
      ((Lp.aestronglyMeasurable (f i)).sub (Lp.aestronglyMeasurable g))]
    refine lintegral_mono_ae ?_
    filter_upwards [hfi] with x hx
    rw [Pi.sub_apply]
    have h0 : max (f i x - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
    have hlip : |posPart (g x)| ≤ |f i x - g x| := by
      have h1 := abs_max_sub_max_le_abs (g x - c) (f i x - c) 0
      rw [h0, sub_zero] at h1
      simpa [posPart, abs_sub_comm] using h1
    simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hlip
  have hzero : ∫⁻ x, ‖posPart (g x)‖ₑ ∂μ = 0 := by
    have hed : Tendsto (fun i => edist (f i) g) l (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.mp htend
    exact le_antisymm (ge_of_tendsto hed hbound) zero_le
  filter_upwards [(lintegral_eq_zero_iff' hmeas.eNorm).mp hzero] with x hx
  have hpos0 : posPart (g x) = 0 := eNorm_eq_zero.mp hx
  exact sub_nonpos.mp (le_trans (le_max_left _ _) (le_of_eq hpos0))

/-- The admissible set `admissibleSet Ω K` is closed under componentwise `L¹(Ω)` convergence
along any nontrivial filter. -/
theorem mem_admissibleSet_of_tendsto_L1 {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → Fin K → TauCeti.BV volume Ω} {v : Fin K → TauCeti.BV volume Ω}
    (hu : ∀ᶠ i in l, u i ∈ admissibleSet Ω K)
    (htend : ∀ k : Fin K, Tendsto (fun i => (u i k).toL1) l (𝓝 (v k).toL1)) :
    v ∈ admissibleSet Ω K := by
  let μ : Measure E := volume.restrict (Ω : Set E)
  refine ⟨fun k => ?_, ?_⟩
  · have hneg : Tendsto (fun i => -(u i k).toL1) l (𝓝 (-(v k).toL1)) :=
      (htend k).neg
    have hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, ((-(u i k).toL1 : E →₁[μ] ℝ) : E → ℝ) x ≤ 0 := by
      filter_upwards [hu] with i hi
      filter_upwards [Lp.coeFn_neg (u i k).toL1, hi.1 k] with x hx1 hx2
      rw [hx1, Pi.neg_apply]
      exact neg_nonpos.mpr hx2
    filter_upwards [Lp.coeFn_neg (v k).toL1,
      ae_nonneg_of_tendsto_L1_sub (c := 0) hle hneg] with x hx1 hx2
    rw [hx1, Pi.neg_apply] at hx2
    exact neg_nonpos.mp hx2
  · let S : ι → E →₁[μ] ℝ := fun i => ∑ k : Fin K, (u i k).toL1
    let T : E →₁[μ] ℝ := ∑ k : Fin K, (v k).toL1
    have htendS : Tendsto S l (𝓝 T) :=
      tendsto_finsetSum Finset.univ fun k _ => htend k
    have hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, (S i : E → ℝ) x ≤ 1 := by
      filter_upwards [hu] with i hi
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => (u i k).toL1), hi.2] with x hx1 hx2
      dsimp [S]
      rw [hx1, Finset.sum_apply]
      exact hx2
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => (v k).toL1),
      ae_nonneg_of_tendsto_L1_sub (c := 1) hle htendS] with x hx1 hx2
    dsimp [T] at hx2
    rw [hx1, Finset.sum_apply] at hx2
    exact hx2

/-! ### Energy Functional -/

/-- The multichannel Chan–Vese fidelity functional
`D_φ(u, a, b) = ∑ k ∫_Ω ((a_k - φ_k(x))² u_k(x) + (b_k - φ_k(x))² (1 - u_k(x))) dx`. -/
def fidelityTerm (Ω : TopologicalSpace.Opens E) {K : ℕ} (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) (a b : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∫ x in (Ω : Set E),
    ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x))

/-- The defining sum of integrals for `fidelityTerm`. -/
theorem fidelityTerm_def (Ω : TopologicalSpace.Opens E) (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) (a b : Fin K → ℝ) :
    fidelityTerm Ω φ u a b =
      ∑ k : Fin K, ∫ x in (Ω : Set E),
        ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) :=
  rfl

/-- The total variation regulariser `Q(u) = ∑ k |Du_k|(Ω)` in `ℝ≥0∞`. -/
def tvRegularizer (Ω : TopologicalSpace.Opens E) {K : ℕ}
    (u : Fin K → TauCeti.BV volume Ω) : ℝ≥0∞ :=
  ∑ k : Fin K, TauCeti.totalVariationOn volume Ω (u k)

/-- The defining sum for `tvRegularizer`. -/
theorem tvRegularizer_def (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω) :
    tvRegularizer Ω u = ∑ k : Fin K, TauCeti.totalVariationOn volume Ω (u k) :=
  rfl

/-- Every `BV(Ω)` tuple has finite total variation regulariser. -/
theorem tvRegularizer_lt_top (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω) :
    tvRegularizer Ω u < ⊤ :=
  ENNReal.sum_lt_top.mpr fun k _ => (u k).totalVariationOn_lt_top

/-- Every `BV(Ω)` tuple has non-top total variation regulariser. -/
theorem tvRegularizer_ne_top (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω) :
    tvRegularizer Ω u ≠ ⊤ :=
  (tvRegularizer_lt_top Ω u).ne

/-- The real-valued total variation regulariser `(tvRegularizer Ω u).toReal`. -/
def tvRegularizerReal (Ω : TopologicalSpace.Opens E) {K : ℕ}
    (u : Fin K → TauCeti.BV volume Ω) : ℝ :=
  (tvRegularizer Ω u).toReal

/-- The defining formula for `tvRegularizerReal`. -/
theorem tvRegularizerReal_def (Ω : TopologicalSpace.Opens E) (u : Fin K → TauCeti.BV volume Ω) :
    tvRegularizerReal Ω u = (tvRegularizer Ω u).toReal :=
  rfl

/-- The real-valued total variation regulariser is nonnegative. -/
theorem tvRegularizerReal_nonneg (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω) :
    0 ≤ tvRegularizerReal Ω u :=
  ENNReal.toReal_nonneg

/-- Coercing `tvRegularizerReal Ω u` back to `ℝ≥0∞` recovers `tvRegularizer Ω u`. -/
@[simp]
theorem ofReal_tvRegularizerReal (Ω : TopologicalSpace.Opens E)
    (u : Fin K → TauCeti.BV volume Ω) :
    ENNReal.ofReal (tvRegularizerReal Ω u) = tvRegularizer Ω u :=
  ENNReal.ofReal_toReal (tvRegularizer_ne_top Ω u)

/-- The infimum `inf_{a, b} D_φ(u, a, b)` of the fidelity functional for fixed `u`. -/
def fidelityInf (Ω : TopologicalSpace.Opens E) {K : ℕ} (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) : ℝ :=
  sInf (Set.range fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2)

/-- The defining infimum for `fidelityInf`. -/
theorem fidelityInf_def (Ω : TopologicalSpace.Opens E) (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) :
    fidelityInf Ω φ u =
      sInf (Set.range fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2) :=
  rfl

/-- The reduced segmentation energy `R_{φ,λ}(u)` taking values in `EReal`:
`λ Q(u) + inf_{a, b} D_φ(u, a, b)` if `u ∈ admissibleSet Ω K`, and `⊤` otherwise. -/
def reducedEnergy (Ω : TopologicalSpace.Opens E) {K : ℕ} (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) : EReal :=
  ⨅ (_ : u ∈ admissibleSet Ω K), ((lam * tvRegularizerReal Ω u + fidelityInf Ω φ u : ℝ) : EReal)

/-- On `admissibleSet Ω K`, `reducedEnergy Ω φ lam u` equals
`((lam * tvRegularizerReal Ω u + fidelityInf Ω φ u : ℝ) : EReal)`. -/
@[simp]
theorem reducedEnergy_of_mem (Ω : TopologicalSpace.Opens E) (φ : FeatureMaps E Ω K) (lam : ℝ)
    {u : Fin K → TauCeti.BV volume Ω} (hu : u ∈ admissibleSet Ω K) :
    reducedEnergy Ω φ lam u = ((lam * tvRegularizerReal Ω u + fidelityInf Ω φ u : ℝ) : EReal) :=
  iInf_pos hu

/-- Outside `admissibleSet Ω K`, `reducedEnergy Ω φ lam u` equals `⊤`. -/
@[simp]
theorem reducedEnergy_of_notMem (Ω : TopologicalSpace.Opens E) (φ : FeatureMaps E Ω K) (lam : ℝ)
    {u : Fin K → TauCeti.BV volume Ω} (hu : u ∉ admissibleSet Ω K) :
    reducedEnergy Ω φ lam u = ⊤ :=
  iInf_neg hu

/-! ### Fidelity Integrability and Quadratic Expansion Helpers -/

omit [OpensMeasurableSpace E] in
private theorem ae_norm_le_norm_of_mem_Lp_top
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖ψ x‖ ≤ ‖ψ‖ := by
  let μ : Measure E := volume.restrict (Ω : Set E)
  have hess : essSup (fun x => ‖ψ x‖ₑ) μ = ENNReal.ofReal ‖ψ‖ := by
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top (Lp.aestronglyMeasurable ψ)]
    exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ)).symm
  have hae : ∀ᵐ x ∂μ, ‖ψ x‖ₑ ≤ essSup (fun y => ‖ψ y‖ₑ) μ := ae_le_essSup
  filter_upwards [hae] with x hx
  rw [hess] at hx
  have hle : (‖ψ x‖ₑ).toReal ≤ ‖ψ‖ := by
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using hle

private theorem integrable_lp_mul_bv (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) :
    Integrable (fun x => ψ x * w x) (volume.restrict (Ω : Set E)) := by
  have hm : AEStronglyMeasurable (fun x => ψ x * w x) (volume.restrict (Ω : Set E)) :=
    (Lp.aestronglyMeasurable ψ).mul w.integrableOn.aestronglyMeasurable
  refine (w.integrableOn.norm.const_mul ‖ψ‖).mono' hm ?_
  filter_upwards [ae_norm_le_norm_of_mem_Lp_top ψ] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem integrable_lp_sq_mul_bv (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) :
    Integrable (fun x => ψ x ^ 2 * w x) (volume.restrict (Ω : Set E)) := by
  have hm : AEStronglyMeasurable (fun x => ψ x ^ 2 * w x) (volume.restrict (Ω : Set E)) :=
    ((Lp.aestronglyMeasurable ψ).pow 2).mul w.integrableOn.aestronglyMeasurable
  refine (w.integrableOn.norm.const_mul (‖ψ‖ ^ 2)).mono' hm ?_
  filter_upwards [ae_norm_le_norm_of_mem_Lp_top ψ] with x hx
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (ψ x)]) hx)
    (norm_nonneg _)

private theorem integrable_sub_sq_mul_bv (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) (c : ℝ) :
    Integrable (fun x => (c - ψ x) ^ 2 * w x) (volume.restrict (Ω : Set E)) := by
  have h1 : Integrable (fun x => c ^ 2 * w x) (volume.restrict (Ω : Set E)) :=
    w.integrableOn.const_mul (c ^ 2)
  have h2 : Integrable (fun x => 2 * c * (ψ x * w x)) (volume.restrict (Ω : Set E)) :=
    (integrable_lp_mul_bv ψ w).const_mul (2 * c)
  have h3 : Integrable (fun x => ψ x ^ 2 * w x) (volume.restrict (Ω : Set E)) :=
    integrable_lp_sq_mul_bv ψ w
  refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem integral_sub_sq_mul_bv (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) (c : ℝ) :
    ∫ x in (Ω : Set E), (c - ψ x) ^ 2 * w x =
      (c ^ 2 * ∫ x in (Ω : Set E), w x) -
        (2 * c * ∫ x in (Ω : Set E), ψ x * w x) +
        (∫ x in (Ω : Set E), ψ x ^ 2 * w x) := by
  have h1 : Integrable (fun x => c ^ 2 * w x) (volume.restrict (Ω : Set E)) :=
    w.integrableOn.const_mul (c ^ 2)
  have h2 : Integrable (fun x => 2 * c * (ψ x * w x)) (volume.restrict (Ω : Set E)) :=
    (integrable_lp_mul_bv ψ w).const_mul (2 * c)
  have h3 : Integrable (fun x => ψ x ^ 2 * w x) (volume.restrict (Ω : Set E)) :=
    integrable_lp_sq_mul_bv ψ w
  have h12 : Integrable (fun x => c ^ 2 * w x - 2 * c * (ψ x * w x))
      (volume.restrict (Ω : Set E)) :=
    h1.sub h2
  have heq : ∫ x in (Ω : Set E), (c - ψ x) ^ 2 * w x =
      ∫ x in (Ω : Set E), (c ^ 2 * w x - 2 * c * (ψ x * w x)) + ψ x ^ 2 * w x := by
    congr 1 with x
    ring
  rw [heq, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul]

private theorem integral_bv_eq_norm_of_ae_nonneg {w : TauCeti.BV volume Ω}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ w x) :
    (∫ x in (Ω : Set E), w x) = ‖w.toL1‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx
  exact (Real.norm_of_nonneg hx).symm

private theorem norm_mul_canonical_eq_integral (w : TauCeti.BV volume Ω)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    ‖w.toL1‖ * (‖w.toL1‖⁻¹ * ∫ x in (Ω : Set E), ψ x * w x) =
      ∫ x in (Ω : Set E), ψ x * w x := by
  by_cases hnorm : ‖w.toL1‖ = 0
  · have hw0 : w = 0 :=
      TauCeti.BV.toL1_injective ((norm_eq_zero.mp hnorm).trans TauCeti.BV.toL1_zero.symm)
    have hint0 : ∫ x in (Ω : Set E), ψ x * w x = 0 := by
      have hae : (fun x => ψ x * w x) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
        filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
        rw [hw0]
        change ψ x * (0 : TauCeti.BV volume Ω) x = 0
        rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hae]
      simp
    rw [hnorm, zero_mul, hint0]
  · rw [← mul_assoc, mul_inv_cancel₀ hnorm, one_mul]

private theorem integral_sub_sq_mul_eq_canonical_add_sq {w : TauCeti.BV volume Ω}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ w x)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) (c : ℝ) :
    ∫ x in (Ω : Set E), (c - ψ x) ^ 2 * w x =
      (∫ x in (Ω : Set E),
        (‖w.toL1‖⁻¹ * (∫ y in (Ω : Set E), ψ y * w y) - ψ x) ^ 2 * w x) +
      ‖w.toL1‖ * (c - ‖w.toL1‖⁻¹ * (∫ y in (Ω : Set E), ψ y * w y)) ^ 2 := by
  have h4 : ‖w.toL1‖ * (‖w.toL1‖⁻¹ * ∫ y in (Ω : Set E), ψ y * w y) =
      ∫ x in (Ω : Set E), ψ x * w x :=
    norm_mul_canonical_eq_integral w ψ
  rw [integral_sub_sq_mul_bv ψ w c,
    integral_sub_sq_mul_bv ψ w (‖w.toL1‖⁻¹ * ∫ y in (Ω : Set E), ψ y * w y),
    integral_bv_eq_norm_of_ae_nonneg hw]
  linear_combination (2 * c - 2 * (‖w.toL1‖⁻¹ * ∫ y in (Ω : Set E), ψ y * w y)) * h4

/-! ### Closed-Form Fidelity Minimiser Set -/

/-- The 1-dimensional fidelity minimiser set `A(w, ψ)` for `w ∈ BV(Ω)` and `ψ ∈ L^∞(Ω)`:
all of `ℝ` when `w = 0`, and the singleton `{‖w‖₁⁻¹ ∫_Ω ψ w}` otherwise. -/
def fidelityMinSet1D {Ω : TopologicalSpace.Opens E} (w : TauCeti.BV volume Ω)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) : Set ℝ :=
  {c : ℝ | w = 0 ∨ c = ‖w.toL1‖⁻¹ * ∫ x in (Ω : Set E), ψ x * w x}

/-- Membership characterisation for `fidelityMinSet1D`. -/
@[simp]
theorem mem_fidelityMinSet1D_iff (w : TauCeti.BV volume Ω)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) (c : ℝ) :
    c ∈ fidelityMinSet1D w ψ ↔
      w = 0 ∨ c = ‖w.toL1‖⁻¹ * ∫ x in (Ω : Set E), ψ x * w x :=
  Iff.rfl

/-- When `w = 0`, `fidelityMinSet1D 0 ψ` is all of `ℝ`. -/
@[simp]
theorem fidelityMinSet1D_zero (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    fidelityMinSet1D (0 : TauCeti.BV volume Ω) ψ = Set.univ := by
  ext c
  simp

/-- When `w ≠ 0`, `fidelityMinSet1D w ψ` is a singleton. -/
theorem fidelityMinSet1D_eq_singleton_of_ne_zero {w : TauCeti.BV volume Ω} (hw : w ≠ 0)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    fidelityMinSet1D w ψ = {‖w.toL1‖⁻¹ * ∫ x in (Ω : Set E), ψ x * w x} := by
  ext c
  simp [hw]

/-- The closed-form fidelity minimiser set
`A(u, φ) = ∏ k A(u_k, φ_k) × ∏ k A(1 - u_k, φ_k)` on a finite-volume open domain `Ω`. -/
def fidelityMinimizerSet {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤) {K : ℕ}
    (u : Fin K → TauCeti.BV volume Ω) (φ : FeatureMaps E Ω K) :
    Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {p | (∀ k : Fin K, p.1 k ∈ fidelityMinSet1D (u k) (φ k)) ∧
    (∀ k : Fin K, p.2 k ∈ fidelityMinSet1D (oneSubBV hΩ (u k)) (φ k))}

/-- Membership characterisation for `fidelityMinimizerSet`. -/
@[simp]
theorem mem_fidelityMinimizerSet_iff (hΩ : volume (Ω : Set E) ≠ ⊤)
    (u : Fin K → TauCeti.BV volume Ω) (φ : FeatureMaps E Ω K)
    (p : (Fin K → ℝ) × (Fin K → ℝ)) :
    p ∈ fidelityMinimizerSet hΩ u φ ↔
      (∀ k : Fin K, p.1 k ∈ fidelityMinSet1D (u k) (φ k)) ∧
        (∀ k : Fin K, p.2 k ∈ fidelityMinSet1D (oneSubBV hΩ (u k)) (φ k)) :=
  Iff.rfl

/-- The canonical choice of fidelity minimiser `(a*, b*) ∈ A(u, φ)`, using `0` in any degenerate
component `u_k = 0` or `1 - u_k = 0`. -/
def canonicalFidelityMinimizer {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    {K : ℕ} (u : Fin K → TauCeti.BV volume Ω) (φ : FeatureMaps E Ω K) :
    (Fin K → ℝ) × (Fin K → ℝ) :=
  (fun k => ‖(u k).toL1‖⁻¹ * ∫ x in (Ω : Set E), φ k x * u k x,
   fun k => ‖(oneSubBV hΩ (u k)).toL1‖⁻¹ *
     ∫ x in (Ω : Set E), φ k x * (oneSubBV hΩ (u k)) x)

/-- The canonical fidelity minimiser always belongs to `fidelityMinimizerSet hΩ u φ`. -/
theorem canonicalFidelityMinimizer_mem (hΩ : volume (Ω : Set E) ≠ ⊤)
    (u : Fin K → TauCeti.BV volume Ω) (φ : FeatureMaps E Ω K) :
    canonicalFidelityMinimizer hΩ u φ ∈ fidelityMinimizerSet hΩ u φ :=
  ⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩

/-- Exact quadratic expansion of `fidelityTerm Ω φ u a b` in `(a, b)` on a finite-volume open
domain `Ω`. -/
theorem fidelityTerm_eq_quadratic_expansion (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) (u : Fin K → TauCeti.BV volume Ω) (a b : Fin K → ℝ) :
    fidelityTerm Ω φ u a b =
      ∑ k : Fin K,
        ((a k ^ 2 * ∫ x in (Ω : Set E), u k x) -
          (2 * a k * ∫ x in (Ω : Set E), φ k x * u k x) +
          (b k ^ 2 * ∫ x in (Ω : Set E), (1 - u k x)) -
          (2 * b k * ∫ x in (Ω : Set E), φ k x * (1 - u k x)) +
          (∫ x in (Ω : Set E), φ k x ^ 2)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hint0 : Integrable (fun x => (a k - φ k x) ^ 2 * u k x)
      (volume.restrict (Ω : Set E)) :=
    integrable_sub_sq_mul_bv (φ k) (u k) (a k)
  have hint1 : Integrable (fun x => (b k - φ k x) ^ 2 * (1 - u k x))
      (volume.restrict (Ω : Set E)) := by
    refine (integrable_sub_sq_mul_bv (φ k) (oneSubBV hΩ (u k)) (b k)).congr ?_
    filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
    rw [hx]
  have hsplit : ∫ x in (Ω : Set E),
      ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) =
      (∫ x in (Ω : Set E), (a k - φ k x) ^ 2 * u k x) +
      (∫ x in (Ω : Set E), (b k - φ k x) ^ 2 * (1 - u k x)) :=
    integral_add hint0 hint1
  have hsub1 : ∫ x in (Ω : Set E), (b k - φ k x) ^ 2 * (1 - u k x) =
      ∫ x in (Ω : Set E), (b k - φ k x) ^ 2 * (oneSubBV hΩ (u k)) x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
    rw [hx]
  have hw1_int : ∫ x in (Ω : Set E), (oneSubBV hΩ (u k)) x =
      ∫ x in (Ω : Set E), (1 - u k x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
    rw [hx]
  have hphi_w1 : ∫ x in (Ω : Set E), φ k x * (oneSubBV hΩ (u k)) x =
      ∫ x in (Ω : Set E), φ k x * (1 - u k x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
    rw [hx]
  have hphi2_w1 : ∫ x in (Ω : Set E), φ k x ^ 2 * (oneSubBV hΩ (u k)) x =
      ∫ x in (Ω : Set E), φ k x ^ 2 * (1 - u k x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
    rw [hx]
  have hphi2_add :
      (∫ x in (Ω : Set E), φ k x ^ 2 * u k x) +
        (∫ x in (Ω : Set E), φ k x ^ 2 * (1 - u k x)) =
      ∫ x in (Ω : Set E), φ k x ^ 2 := by
    have hint_phi2_1 : Integrable (fun x => φ k x ^ 2 * (1 - u k x))
        (volume.restrict (Ω : Set E)) := by
      refine Integrable.congr (integrable_lp_sq_mul_bv (φ k) (oneSubBV hΩ (u k))) ?_
      filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
      rw [hx]
    rw [← integral_add (integrable_lp_sq_mul_bv (φ k) (u k)) hint_phi2_1]
    congr 1 with x
    ring
  rw [hsplit, hsub1, integral_sub_sq_mul_bv (φ k) (u k) (a k),
    integral_sub_sq_mul_bv (φ k) (oneSubBV hΩ (u k)) (b k), hw1_int, hphi_w1, hphi2_w1]
  linarith [hphi2_add]

/-- Completed-square decomposition of `fidelityTerm Ω φ u a b` around
`canonicalFidelityMinimizer hΩ u φ` for `u ∈ admissibleSet Ω K`. -/
theorem fidelityTerm_eq_canonical_add_sq (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (a b : Fin K → ℝ) :
    fidelityTerm Ω φ u a b =
      fidelityTerm Ω φ u (canonicalFidelityMinimizer hΩ u φ).1
        (canonicalFidelityMinimizer hΩ u φ).2 +
      ∑ k : Fin K,
        (‖(u k).toL1‖ * (a k - (canonicalFidelityMinimizer hΩ u φ).1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ *
            (b k - (canonicalFidelityMinimizer hΩ u φ).2 k) ^ 2) := by
  let pStar := canonicalFidelityMinimizer hΩ u φ
  have hterm : ∀ k : Fin K,
      ∫ x in (Ω : Set E), ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) =
        (∫ x in (Ω : Set E),
          ((pStar.1 k - φ k x) ^ 2 * u k x + (pStar.2 k - φ k x) ^ 2 * (1 - u k x))) +
        (‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2) := by
    intro k
    have hw₀ : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x :=
      ae_nonneg_of_mem_admissibleSet hu k
    have hw₁ : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ (oneSubBV hΩ (u k)) x := by
      filter_upwards [coeFn_oneSubBV hΩ (u k),
        ae_one_sub_nonneg_of_mem_admissibleSet hu k] with x hx1 hx2
      rwa [hx1]
    have hint_f : ∀ c : ℝ,
        Integrable (fun x => (c - φ k x) ^ 2 * u k x) (volume.restrict (Ω : Set E)) :=
      fun c => integrable_sub_sq_mul_bv (φ k) (u k) c
    have hint_g : ∀ c : ℝ,
        Integrable (fun x => (c - φ k x) ^ 2 * (1 - u k x)) (volume.restrict (Ω : Set E)) := by
      intro c
      refine (integrable_sub_sq_mul_bv (φ k) (oneSubBV hΩ (u k)) c).congr ?_
      filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
      rw [hx]
    have hcongr : ∀ c : ℝ,
        ∫ x in (Ω : Set E), (c - φ k x) ^ 2 * (1 - u k x) =
          ∫ x in (Ω : Set E), (c - φ k x) ^ 2 * (oneSubBV hΩ (u k)) x := by
      intro c
      refine integral_congr_ae ?_
      filter_upwards [coeFn_oneSubBV hΩ (u k)] with x hx
      rw [hx]
    have h0 := integral_sub_sq_mul_eq_canonical_add_sq hw₀ (φ k) (a k)
    have h1 := integral_sub_sq_mul_eq_canonical_add_sq hw₁ (φ k) (b k)
    have hp1 : pStar.1 k = ‖(u k).toL1‖⁻¹ * (∫ y in (Ω : Set E), φ k y * u k y) := rfl
    have hp2 : pStar.2 k = ‖(oneSubBV hΩ (u k)).toL1‖⁻¹ *
        (∫ y in (Ω : Set E), φ k y * (oneSubBV hΩ (u k)) y) := rfl
    rw [integral_add (hint_f (a k)) (hint_g (b k)),
      integral_add (hint_f (pStar.1 k)) (hint_g (pStar.2 k)),
      hcongr (b k), hcongr (pStar.2 k), h0, h1]
    simp_rw [← hp1, ← hp2]
    ring
  rw [fidelityTerm_def]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  rfl

/-- For `u ∈ admissibleSet Ω K`, a pair `(a, b)` lies in `fidelityMinimizerSet hΩ u φ` if and only
if it is a global minimiser of `(a, b) ↦ D_φ(u, a, b)` on `ℝ^K × ℝ^K`. -/
theorem mem_fidelityMinimizerSet_iff_isMinOn (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (a b : Fin K → ℝ) :
    (a, b) ∈ fidelityMinimizerSet hΩ u φ ↔
      IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2)
        Set.univ (a, b) := by
  let pStar := canonicalFidelityMinimizer hΩ u φ
  have hnonneg : ∀ p : (Fin K → ℝ) × (Fin K → ℝ),
      0 ≤ ∑ k : Fin K,
        (‖(u k).toL1‖ * (p.1 k - pStar.1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ * (p.2 k - pStar.2 k) ^ 2) := by
    intro p
    refine Finset.sum_nonneg fun k _ => add_nonneg
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  constructor
  · intro hab p _
    change fidelityTerm Ω φ u a b ≤ fidelityTerm Ω φ u p.1 p.2
    have hzero : ∑ k : Fin K,
        (‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk1 : ‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 = 0 := by
        rcases hab.1 k with h0 | ha
        · simp [h0]
        · have ha' : a k = pStar.1 k := ha
          simp [ha']
      have hk2 : ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2 = 0 := by
        rcases hab.2 k with h0 | hb
        · simp [h0]
        · have hb' : b k = pStar.2 k := hb
          simp [hb']
      rw [hk1, hk2, add_zero]
    rw [fidelityTerm_eq_canonical_add_sq hΩ φ hu a b, hzero, add_zero,
      fidelityTerm_eq_canonical_add_sq hΩ φ hu p.1 p.2]
    exact le_add_of_nonneg_right (hnonneg p)
  · intro hmin
    have hle : fidelityTerm Ω φ u a b ≤ fidelityTerm Ω φ u pStar.1 pStar.2 :=
      hmin (Set.mem_univ pStar)
    rw [fidelityTerm_eq_canonical_add_sq hΩ φ hu a b] at hle
    have hsum0 : ∑ k : Fin K,
        (‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2) = 0 :=
      le_antisymm (by linarith) (hnonneg (a, b))
    have hterm0 : ∀ k ∈ Finset.univ,
        ‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 +
          ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg
        (mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hsum0
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have hk := hterm0 k (Finset.mem_univ k)
      have h1_nonneg : 0 ≤ ‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 :=
        mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have h2_nonneg : 0 ≤ ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2 :=
        mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have hk1 : ‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hk1 with hnorm | hsq
      · exact Or.inl
          (TauCeti.BV.toL1_injective ((norm_eq_zero.mp hnorm).trans TauCeti.BV.toL1_zero.symm))
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · have hk := hterm0 k (Finset.mem_univ k)
      have h1_nonneg : 0 ≤ ‖(u k).toL1‖ * (a k - pStar.1 k) ^ 2 :=
        mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have h2_nonneg : 0 ≤ ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2 :=
        mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have hk2 : ‖(oneSubBV hΩ (u k)).toL1‖ * (b k - pStar.2 k) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hk2 with hnorm | hsq
      · exact Or.inl
          (TauCeti.BV.toL1_injective ((norm_eq_zero.mp hnorm).trans TauCeti.BV.toL1_zero.symm))
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- When `u_k ≠ 0` and `1 - u_k ≠ 0` for all `k`, the fidelity minimiser set is the singleton
`{canonicalFidelityMinimizer hΩ u φ}`. -/
theorem fidelityMinimizerSet_eq_singleton_of_ne_zero (hΩ : volume (Ω : Set E) ≠ ⊤)
    (u : Fin K → TauCeti.BV volume Ω) (φ : FeatureMaps E Ω K)
    (hu₀ : ∀ k : Fin K, u k ≠ 0) (hu₁ : ∀ k : Fin K, oneSubBV hΩ (u k) ≠ 0) :
    fidelityMinimizerSet hΩ u φ = {canonicalFidelityMinimizer hΩ u φ} := by
  ext ⟨a, b⟩
  simp only [mem_fidelityMinimizerSet_iff, mem_fidelityMinSet1D_iff, hu₀, hu₁, false_or,
    Set.mem_singleton_iff, Prod.ext_iff, funext_iff]
  rfl

/-- When `u = 0`, the first-coordinate projection of `fidelityMinimizerSet hΩ u φ` is all of
`Fin K → ℝ`. -/
theorem fidelityMinimizerSet_fst_eq_univ_of_eq_zero (hΩ : volume (Ω : Set E) ≠ ⊤)
    {u : Fin K → TauCeti.BV volume Ω} (hu : u = 0) (φ : FeatureMaps E Ω K) :
    Prod.fst '' fidelityMinimizerSet hΩ u φ = Set.univ := by
  ext a
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  refine ⟨(a, (canonicalFidelityMinimizer hΩ u φ).2), ⟨fun k => ?_, fun _ => Or.inr rfl⟩, rfl⟩
  simp [hu]

/-- When `u_k = 0` for a given channel `k`, any real value `r` can be chosen for `a_k` in
`fidelityMinimizerSet hΩ u φ`. -/
theorem exists_mem_fidelityMinimizerSet_of_eq_zero (hΩ : volume (Ω : Set E) ≠ ⊤)
    {u : Fin K → TauCeti.BV volume Ω} {k : Fin K} (hk : u k = 0)
    (φ : FeatureMaps E Ω K) (r : ℝ) :
    ∃ p ∈ fidelityMinimizerSet hΩ u φ, p.1 k = r := by
  classical
  refine ⟨(Function.update (canonicalFidelityMinimizer hΩ u φ).1 k r,
    (canonicalFidelityMinimizer hΩ u φ).2), ⟨fun j => ?_, fun _ => Or.inr rfl⟩, ?_⟩
  · by_cases hj : j = k
    · subst hj
      exact Or.inl hk
    · dsimp
      rw [Function.update_of_ne hj]
      exact Or.inr rfl
  · simp

/-! ### Energy Bounds and Infimum Attained at Canonical Minimiser -/

/-- For `u ∈ admissibleSet Ω K` on a finite-volume open domain `Ω`, the infimum `fidelityInf Ω φ u`
is attained at `canonicalFidelityMinimizer hΩ u φ`. -/
theorem fidelityInf_eq_fidelityTerm_canonical (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) :
    fidelityInf Ω φ u =
      fidelityTerm Ω φ u (canonicalFidelityMinimizer hΩ u φ).1
        (canonicalFidelityMinimizer hΩ u φ).2 := by
  let pStar := canonicalFidelityMinimizer hΩ u φ
  have hmin : IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2)
      Set.univ pStar :=
    (mem_fidelityMinimizerSet_iff_isMinOn hΩ φ hu pStar.1 pStar.2).mp
      (canonicalFidelityMinimizer_mem hΩ u φ)
  have hle : ∀ y ∈ Set.range (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2),
      fidelityTerm Ω φ u pStar.1 pStar.2 ≤ y := by
    rintro y ⟨p, rfl⟩
    exact hmin (Set.mem_univ p)
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨pStar, rfl⟩⟩ hle)
  exact csInf_le ⟨fidelityTerm Ω φ u pStar.1 pStar.2, hle⟩ ⟨pStar, rfl⟩

/-- For every `u ∈ admissibleSet Ω K` and `(a, b)`, `fidelityTerm Ω φ u a b ≥ 0`. -/
theorem fidelityTerm_nonneg (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (a b : Fin K → ℝ) :
    0 ≤ fidelityTerm Ω φ u a b := by
  refine Finset.sum_nonneg fun k _ => integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_mem_admissibleSet hu k,
    ae_one_sub_nonneg_of_mem_admissibleSet hu k] with x hx0 hx1
  exact add_nonneg (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (sq_nonneg _) hx1)

/-- For every `u ∈ admissibleSet Ω K`, `fidelityInf Ω φ u ≥ 0`. -/
theorem fidelityInf_nonneg (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) :
    0 ≤ fidelityInf Ω φ u := by
  refine Real.sInf_nonneg ?_
  rintro y ⟨p, rfl⟩
  exact fidelityTerm_nonneg φ hu p.1 p.2

/-- For `0 ≤ λ` and `u ∈ admissibleSet Ω K`, `reducedEnergy Ω φ lam u ≥ 0`. -/
theorem reducedEnergy_nonneg_of_mem (φ : FeatureMaps E Ω K) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : Fin K → TauCeti.BV volume Ω} (hu : u ∈ admissibleSet Ω K) :
    0 ≤ reducedEnergy Ω φ lam u := by
  rw [reducedEnergy_of_mem Ω φ lam hu, EReal.coe_nonneg]
  exact add_nonneg (mul_nonneg hlam (tvRegularizerReal_nonneg Ω u)) (fidelityInf_nonneg φ hu)

/-- `reducedEnergy Ω φ lam u < ⊤` if and only if `u ∈ admissibleSet Ω K`. -/
theorem reducedEnergy_lt_top_iff (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω φ lam u < ⊤ ↔ u ∈ admissibleSet Ω K := by
  by_cases hu : u ∈ admissibleSet Ω K
  · simp only [hu, iff_true]
    rw [reducedEnergy_of_mem Ω φ lam hu]
    exact EReal.coe_lt_top _
  · simp [hu]

/-- `reducedEnergy Ω φ lam u = ⊤` if and only if `u ∉ admissibleSet Ω K`. -/
theorem reducedEnergy_eq_top_iff (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω φ lam u = ⊤ ↔ u ∉ admissibleSet Ω K := by
  by_cases hu : u ∈ admissibleSet Ω K
  · simp only [hu, not_true_eq_false, iff_false]
    exact ((reducedEnergy_lt_top_iff φ lam u).mpr hu).ne
  · simp [hu]

/-- For `1 ≤ λ`, the total variation regulariser `tvRegularizer Ω u` is bounded above by
`reducedEnergy Ω φ lam u`. -/
theorem tvRegularizer_le_reducedEnergy (φ : FeatureMaps E Ω K) {lam : ℝ} (hlam : 1 ≤ lam)
    (u : Fin K → TauCeti.BV volume Ω) :
    (tvRegularizer Ω u : EReal) ≤ reducedEnergy Ω φ lam u := by
  by_cases hu : u ∈ admissibleSet Ω K
  · rw [reducedEnergy_of_mem Ω φ lam hu, ← ofReal_tvRegularizerReal Ω u,
      EReal.coe_ennreal_ofReal, max_eq_left (tvRegularizerReal_nonneg Ω u), EReal.coe_le_coe_iff]
    have htv : tvRegularizerReal Ω u ≤ lam * tvRegularizerReal Ω u :=
      le_mul_of_one_le_left (tvRegularizerReal_nonneg Ω u) hlam
    linarith [fidelityInf_nonneg φ hu]
  · rw [reducedEnergy_of_notMem Ω φ lam hu]
    exact le_top

/-- For `u ∈ BV(Ω)^K`, `(lam : EReal) * (tvRegularizer Ω u : EReal) ≤ reducedEnergy Ω φ lam u`. -/
theorem mul_tvRegularizer_le_reducedEnergy (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) :
    (lam : EReal) * (tvRegularizer Ω u : EReal) ≤ reducedEnergy Ω φ lam u := by
  by_cases hu : u ∈ admissibleSet Ω K
  · rw [reducedEnergy_of_mem Ω φ lam hu, ← ofReal_tvRegularizerReal Ω u,
      EReal.coe_ennreal_ofReal, max_eq_left (tvRegularizerReal_nonneg Ω u), ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (fidelityInf_nonneg φ hu)
  · rw [reducedEnergy_of_notMem Ω φ lam hu]
    exact le_top

end Model

end Papers.arxiv_2302_02214
