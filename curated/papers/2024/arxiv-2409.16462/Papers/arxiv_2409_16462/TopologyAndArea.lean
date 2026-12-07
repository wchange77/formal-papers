module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Bernal and Jim Lawrence, "Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming", arXiv:2409.16462v1, https://arxiv.org/abs/2409.16462v1 (2023 NIST Technical Note
2274, DOI: 10.6028/NIST.TN.2274). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Topology.Order.RegionBetween

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Homeomorphisms, Elementary Regions, and Surface Area

This module formalizes Section 2 of Javier Bernal and Jim Lawrence,
"Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming"
(`arXiv:2409.16462v1`).

We work over the canonical parameter plane `ℝ × ℝ` equipped with product Lebesgue measure `volume`,
and 3-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)` equipped with its `L²` norm and the
Euclidean cross product `Papers.arxiv_2409_16462.euclidCross`.

## Main declarations

- `Papers.arxiv_2409_16462.euclidCross`: 3-dimensional cross product on
  `EuclideanSpace ℝ (Fin 3)`, together with bilinearity, anticommutativity, self-cancellation, and
  orthogonality lemmas.
- `Papers.arxiv_2409_16462.simplyConnectedSpace_iff_of_homeomorph`: homeomorphic topological spaces
  are simultaneously simply connected.
- `Papers.arxiv_2409_16462.image_frontier_eq_frontier_image_of_isCompact` and
  `Papers.arxiv_2409_16462.image_frontier_eq_frontier_image_of_isClosed`:
  homeomorphic embeddings of compact (or closed) subsets of `ℝ × ℝ` preserve topological frontiers
  (established via Brouwer's invariance of domain).
- `Papers.arxiv_2409_16462.unitSquare`, `Papers.arxiv_2409_16462.IsElementaryRegionX`,
  `Papers.arxiv_2409_16462.IsElementaryRegionY`, `Papers.arxiv_2409_16462.IsElementaryRegion`:
  elementary regions in `ℝ × ℝ` defined via `TauCeti.closedRegionBetween`, together with
  compactness, closedness, measurability, and simple connectivity.
- `Papers.arxiv_2409_16462.partialU`, `Papers.arxiv_2409_16462.partialV`,
  `Papers.arxiv_2409_16462.normalVec`, `Papers.arxiv_2409_16462.IsRegularParam`,
  `Papers.arxiv_2409_16462.surfaceArea`, and `Papers.arxiv_2409_16462.jacobianDet`:
  differential-geometric quantities of a parametrized surface
  `c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2409_16462.normalVec_comp`, `Papers.arxiv_2409_16462.isRegularParam_comp`,
  `Papers.arxiv_2409_16462.surfaceArea_comp`, and
  `Papers.arxiv_2409_16462.isRegularParam_and_surfaceArea_comp`: chain rule for the normal vector,
  preservation of regularity, and invariance of surface area under `C¹` reparametrization.

## Source correspondence

- Section 2, Theorem 1 (lines 164–165):
  `Papers.arxiv_2409_16462.simplyConnectedSpace_iff_of_homeomorph`.
- Section 2, Theorem 2 (lines 166–177):
  `Papers.arxiv_2409_16462.image_frontier_eq_frontier_image_of_isCompact` (generalizing Theorem 2
  via Brouwer's invariance of domain without requiring simple connectivity).
- Section 1 & Section 2, elementary regions and unit square (lines 76–81):
  `Papers.arxiv_2409_16462.unitSquare`, `Papers.arxiv_2409_16462.IsElementaryRegionX`,
  `Papers.arxiv_2409_16462.IsElementaryRegionY`, `Papers.arxiv_2409_16462.IsElementaryRegion`.
- Section 2, tangent vectors, normal vector, regularity, and area formula (lines 179–231):
  `Papers.arxiv_2409_16462.partialU`, `Papers.arxiv_2409_16462.partialV`,
  `Papers.arxiv_2409_16462.normalVec`, `Papers.arxiv_2409_16462.normalVec_orth_partialU`,
  `Papers.arxiv_2409_16462.normalVec_orth_partialV`, `Papers.arxiv_2409_16462.IsRegularParam`,
  `Papers.arxiv_2409_16462.surfaceArea`, `Papers.arxiv_2409_16462.jacobianDet`.
- Section 2, Theorem 3 (lines 233–280):
  `Papers.arxiv_2409_16462.normalVec_comp`, `Papers.arxiv_2409_16462.isRegularParam_comp`,
  `Papers.arxiv_2409_16462.surfaceArea_comp`, and
  `Papers.arxiv_2409_16462.isRegularParam_and_surfaceArea_comp`.
-/

public section

open scoped Matrix RealInnerProductSpace
open MeasureTheory Set Topology

namespace Papers.arxiv_2409_16462

/-! ### Euclidean cross product in `ℝ³` -/

/-- The 3-dimensional cross product on `EuclideanSpace ℝ (Fin 3)`, transporting Mathlib's
`crossProduct` on `Fin 3 → ℝ` along `WithLp.toLp 2` / `WithLp.ofLp`. -/
def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rfl

@[simp]
theorem ofLp_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (euclidCross u v) = WithLp.ofLp u ⨯₃ WithLp.ofLp v := by
  rfl

@[simp]
theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u u = 0 := by
  ext i
  exact congr_fun (cross_self (WithLp.ofLp u)) i

theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = -euclidCross v u := by
  ext i
  change (WithLp.ofLp u ⨯₃ WithLp.ofLp v) i = -((WithLp.ofLp v ⨯₃ WithLp.ofLp u) i)
  have h := congr_fun (cross_anticomm (WithLp.ofLp u) (WithLp.ofLp v)) i
  change -((WithLp.ofLp u ⨯₃ WithLp.ofLp v) i) = (WithLp.ofLp v ⨯₃ WithLp.ofLp u) i at h
  linarith

@[simp]
theorem euclidCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) : euclidCross 0 v = 0 := by
  ext i
  change ((0 : Fin 3 → ℝ) ⨯₃ WithLp.ofLp v) i = 0
  simp

@[simp]
theorem euclidCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u 0 = 0 := by
  ext i
  change (WithLp.ofLp u ⨯₃ (0 : Fin 3 → ℝ)) i = 0
  simp

@[simp]
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  ext i
  change ((WithLp.ofLp u₁ + WithLp.ofLp u₂) ⨯₃ WithLp.ofLp v) i =
    (WithLp.ofLp u₁ ⨯₃ WithLp.ofLp v) i + (WithLp.ofLp u₂ ⨯₃ WithLp.ofLp v) i
  simp [map_add]

@[simp]
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  ext i
  change (WithLp.ofLp u ⨯₃ (WithLp.ofLp v₁ + WithLp.ofLp v₂)) i =
    (WithLp.ofLp u ⨯₃ WithLp.ofLp v₁) i + (WithLp.ofLp u ⨯₃ WithLp.ofLp v₂) i
  simp [map_add]

@[simp]
theorem euclidCross_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (a • u) v = a • euclidCross u v := by
  ext i
  change ((a • WithLp.ofLp u) ⨯₃ WithLp.ofLp v) i = a * (WithLp.ofLp u ⨯₃ WithLp.ofLp v) i
  simp [map_smul]

@[simp]
theorem euclidCross_smul_right (a : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (a • v) = a • euclidCross u v := by
  ext i
  change (WithLp.ofLp u ⨯₃ (a • WithLp.ofLp v)) i = a * (WithLp.ofLp u ⨯₃ WithLp.ofLp v) i
  simp [map_smul]

@[simp]
theorem inner_euclidCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) u = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp only [ofLp_euclidCross, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

@[simp]
theorem inner_euclidCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (euclidCross u v) v = 0 := by
  rw [euclidCross_anticomm, inner_neg_left, inner_euclidCross_left, neg_zero]

/-! ### Homeomorphisms, simple connectivity, and boundary invariance -/

/-- Homeomorphic topological spaces are simultaneously simply connected. -/
theorem simplyConnectedSpace_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : SimplyConnectedSpace X ↔ SimplyConnectedSpace Y :=
  e.toHomotopyEquiv.simplyConnectedSpace_iff

/-- A homeomorphism onto a closed subset of `ℝ × ℝ` maps the topological frontier of the domain
onto the topological frontier of the codomain. -/
theorem image_frontier_eq_frontier_image_of_isClosed {D E : Set (ℝ × ℝ)}
    (hE : IsClosed E) (e : D ≃ₜ E) :
    (fun p : D ↦ (e p : ℝ × ℝ)) '' {p : D | (p : ℝ × ℝ) ∈ frontier D} = frontier E := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (e.coe_apply_mem_frontier_iff (E := ℝ × ℝ) (F := ℝ × ℝ) rfl p).mpr hp
  · intro hq
    have hqE : q ∈ E := hE.frontier_subset hq
    refine ⟨e.symm ⟨q, hqE⟩, ?_, by simp⟩
    have hiff := e.coe_apply_mem_frontier_iff (E := ℝ × ℝ) (F := ℝ × ℝ) rfl (e.symm ⟨q, hqE⟩)
    rw [e.apply_symm_apply] at hiff
    exact hiff.mp hq

/-- If `D ⊆ ℝ × ℝ` is compact and `h : ℝ × ℝ → ℝ × ℝ` is continuous and injective on `D`
(so `h` restricts to a homeomorphism `D ≃ₜ h '' D`), then `h` maps `frontier D` onto
`frontier (h '' D)`. -/
theorem image_frontier_eq_frontier_image_of_isCompact {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    {h : ℝ × ℝ → ℝ × ℝ} (hcont : ContinuousOn h D) (hinj : InjOn h D) :
    h '' frontier D = frontier (h '' D) := by
  have hcomp : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : D → h '' D := fun p ↦ ⟨h p, mem_image_of_mem h p.2⟩
  have hf_cont : Continuous f :=
    (hcont.comp_continuous continuous_subtype_val fun p ↦ p.2).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ hp ↦ Subtype.ext (hinj p₁.2 p₂.2 (congrArg Subtype.val hp)), ?_⟩
    rintro ⟨y, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  let e : D ≃ₜ h '' D := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  have he_val : ∀ p : D, (e p : ℝ × ℝ) = h p := fun _ ↦ rfl
  have hDclosed : IsClosed D := hD.isClosed
  have hEclosed : IsClosed (h '' D) := (hD.image_of_continuousOn hcont).isClosed
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpD : p ∈ D := hDclosed.frontier_subset hp
    have := (e.coe_apply_mem_frontier_iff (E := ℝ × ℝ) (F := ℝ × ℝ) rfl ⟨p, hpD⟩).mpr hp
    simpa [he_val] using this
  · intro hq
    have hqE : q ∈ h '' D := hEclosed.frontier_subset hq
    let p : D := e.symm ⟨q, hqE⟩
    have hval : (e p : ℝ × ℝ) = q := by simp [p]
    have hp_front : (p : ℝ × ℝ) ∈ frontier D := by
      have hiff := e.coe_apply_mem_frontier_iff (E := ℝ × ℝ) (F := ℝ × ℝ) rfl p
      rw [hval] at hiff
      exact hiff.mp hq
    refine ⟨p, hp_front, ?_⟩
    rwa [he_val] at hval

/-! ### Unit square and elementary regions in `ℝ × ℝ` -/

/-- The closed unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem unitSquare_def : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rfl

@[simp]
theorem mem_unitSquare {p : ℝ × ℝ} : p ∈ unitSquare ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- The closed unit square `[0, 1] × [0, 1]` is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

/-- The closed unit square `[0, 1] × [0, 1]` is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare :=
  isCompact_unitSquare.isClosed

/-- The closed unit square `[0, 1] × [0, 1]` is measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The closed unit square `[0, 1] × [0, 1]` has unique derivatives at every point. -/
theorem uniqueDiffOn_unitSquare : UniqueDiffOn ℝ unitSquare :=
  uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one

/-- The closed unit square `[0, 1] × [0, 1]` is convex. -/
theorem convex_unitSquare : Convex ℝ unitSquare :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)

/-- The closed unit square `[0, 1] × [0, 1]` is simply connected. -/
theorem isSimplyConnected_unitSquare : IsSimplyConnected unitSquare := by
  have hne : unitSquare.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one,
    left_mem_Icc.mpr zero_le_one⟩⟩
  have := convex_unitSquare.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible unitSquare

/-- An `x`-simple (vertically bounded) elementary region in `ℝ × ℝ`: there exist a nonempty closed
bounded interval `[a, b]` and continuous functions `f, g : ℝ → ℝ` with `f ≤ g` on `[a, b]` such
that `D = {(x, y) | x ∈ [a, b] ∧ f x ≤ y ≤ g x}`. -/
def IsElementaryRegionX (D : Set (ℝ × ℝ)) : Prop :=
  ∃ (a b : ℝ) (f g : ℝ → ℝ), a ≤ b ∧ ContinuousOn f (Icc a b) ∧ ContinuousOn g (Icc a b) ∧
    (∀ x ∈ Icc a b, f x ≤ g x) ∧ D = TauCeti.closedRegionBetween f g (Icc a b)

/-- A `y`-simple (horizontally bounded) elementary region in `ℝ × ℝ`: the image of an `x`-simple
elementary region under coordinate swap `Prod.swap`. -/
def IsElementaryRegionY (D : Set (ℝ × ℝ)) : Prop :=
  ∃ (c d : ℝ) (f g : ℝ → ℝ), c ≤ d ∧ ContinuousOn f (Icc c d) ∧ ContinuousOn g (Icc c d) ∧
    (∀ y ∈ Icc c d, f y ≤ g y) ∧ D = Prod.swap '' TauCeti.closedRegionBetween f g (Icc c d)

/-- An elementary region in `ℝ × ℝ`: a region defined by restricting one coordinate between two
continuous functions of the remaining coordinate over a nonempty bounded closed interval. -/
def IsElementaryRegion (D : Set (ℝ × ℝ)) : Prop :=
  IsElementaryRegionX D ∨ IsElementaryRegionY D

/-- The unit square `[0, 1] × [0, 1]` is an `x`-simple elementary region. -/
theorem isElementaryRegionX_unitSquare : IsElementaryRegionX unitSquare := by
  refine ⟨0, 1, Function.const ℝ 0, Function.const ℝ 1, zero_le_one, continuousOn_const,
    continuousOn_const, fun _ _ ↦ zero_le_one, ?_⟩
  rw [TauCeti.closedRegionBetween_const, unitSquare_def]

/-- The unit square `[0, 1] × [0, 1]` is an elementary region. -/
theorem isElementaryRegion_unitSquare : IsElementaryRegion unitSquare :=
  Or.inl isElementaryRegionX_unitSquare

private theorem isClosed_closedRegionBetween_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsClosed (TauCeti.closedRegionBetween f g (Icc a b)) :=
  TauCeti.isClosed_closedRegionBetween isClosed_Icc hf hg

private theorem isCompact_closedRegionBetween_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsCompact (TauCeti.closedRegionBetween f g (Icc a b)) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨xM, -, hxM⟩ := isCompact_Icc.exists_isMaxOn hne hg
  have hbox : IsCompact (Icc a b ×ˢ Icc (f xm) (g xM)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_closedRegionBetween_Icc hf hg) ?_
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hfy, hyg⟩ := TauCeti.mem_closedRegionBetween.mp hp
  exact ⟨hx, (hxm hx).trans hfy, hyg.trans (hxM hx)⟩

private theorem contractibleSpace_closedRegionBetween_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    ContractibleSpace (TauCeti.closedRegionBetween f g (Icc a b)) := by
  let D := TauCeti.closedRegionBetween f g (Icc a b)
  let p₀ : D := ⟨(a, f a), TauCeti.mem_closedRegionBetween.mpr
    ⟨left_mem_Icc.mpr hab, le_rfl, hfg a (left_mem_Icc.mpr hab)⟩⟩
  -- Two-stage contraction: for `t ≤ 1/2`, contract each vertical fiber `(x, y)` linearly onto
  -- `(x, f x)`; for `t ≥ 1/2`, slide `(x, f x)` along the graph of `f` to `(a, f a)`.
  let xStep (t x : ℝ) : ℝ :=
    (1 - max 0 (2 * t - 1)) * x + max 0 (2 * t - 1) * a
  let yStep (t x y : ℝ) : ℝ :=
    (1 - min 1 (2 * t)) * y + min 1 (2 * t) * f x + (f (xStep t x) - f x)
  have hxStep_mem : ∀ (t : unitInterval) (p : D), xStep t p.1.1 ∈ Icc a b := by
    intro t p
    have hmemp := TauCeti.mem_closedRegionBetween.mp p.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : 0 ≤ max (0 : ℝ) (2 * (t : ℝ) - 1) := le_max_left _ _
    have hs1 : max (0 : ℝ) (2 * (t : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith)
    simp only [xStep]
    constructor <;> nlinarith [hmemp.1.1, hmemp.1.2]
  have hmem : ∀ (t : unitInterval) (p : D), (xStep t p.1.1, yStep t p.1.1 p.1.2) ∈ D := by
    intro t p
    have hmemp := TauCeti.mem_closedRegionBetween.mp p.2
    refine TauCeti.mem_closedRegionBetween.mpr ⟨hxStep_mem t p, ?_⟩
    by_cases h : (t : ℝ) ≤ (1 : ℝ) / 2
    · have hmax : max (0 : ℝ) (2 * (t : ℝ) - 1) = 0 := max_eq_left (by linarith)
      have hmin : min (1 : ℝ) (2 * (t : ℝ)) = 2 * (t : ℝ) := min_eq_right (by linarith)
      have hxEq : xStep t p.1.1 = p.1.1 := by simp [xStep, hmax]
      have hyEq : yStep t p.1.1 p.1.2 = (1 - 2 * (t : ℝ)) * p.1.2 + 2 * (t : ℝ) * f p.1.1 := by
        simp [yStep, hmin, hxEq]
      rw [hxEq, hyEq]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have h12t : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
      constructor <;> nlinarith [hmemp.2.1, hmemp.2.2]
    · have hmin : min (1 : ℝ) (2 * (t : ℝ)) = 1 := min_eq_left (by linarith)
      have hyEq : yStep t p.1.1 p.1.2 = f (xStep t p.1.1) := by
        simp [yStep, hmin]
      rw [hyEq]
      exact ⟨le_rfl, hfg _ (hxStep_mem t p)⟩
  have hxStep_cont : Continuous (fun q : unitInterval × D ↦ xStep q.1 q.2.1.1) := by
    have h1 : Continuous (fun q : unitInterval × D ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun q : unitInterval × D ↦ q.2.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hmax : Continuous (fun q : unitInterval × D ↦ max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) :=
      continuous_const.max ((continuous_const.mul h1).sub continuous_const)
    exact ((continuous_const.sub hmax).mul h2).add (hmax.mul continuous_const)
  have hf_xStep_cont : Continuous (fun q : unitInterval × D ↦ f (xStep q.1 q.2.1.1)) :=
    hf.comp_continuous hxStep_cont fun q ↦ hxStep_mem q.1 q.2
  have hf_x_cont : Continuous (fun q : unitInterval × D ↦ f q.2.1.1) :=
    hf.comp_continuous (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      fun q ↦ (TauCeti.mem_closedRegionBetween.mp q.2.2).1
  have hyStep_cont : Continuous (fun q : unitInterval × D ↦ yStep q.1 q.2.1.1 q.2.1.2) := by
    have h1 : Continuous (fun q : unitInterval × D ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : unitInterval × D ↦ q.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hmin : Continuous (fun q : unitInterval × D ↦ min (1 : ℝ) (2 * (q.1 : ℝ))) :=
      continuous_const.min (continuous_const.mul h1)
    exact (((continuous_const.sub hmin).mul hy).add (hmin.mul hf_x_cont)).add
      (hf_xStep_cont.sub hf_x_cont)
  refine (contractible_iff_id_nullhomotopic D).mpr ⟨p₀, ⟨⟨⟨
    fun q ↦ ⟨(xStep q.1 q.2.1.1, yStep q.1 q.2.1.1 q.2.1.2), hmem q.1 q.2⟩,
    (hxStep_cont.prodMk hyStep_cont).subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · intro p
    ext <;> simp [xStep, yStep]
  · intro p
    ext
    · change xStep 1 p.1.1 = a
      simp only [xStep]
      norm_num
    · change yStep 1 p.1.1 p.1.2 = f a
      simp only [yStep, xStep]
      norm_num

/-- Every elementary region is closed. -/
theorem IsElementaryRegion.isClosed {D : Set (ℝ × ℝ)} (hD : IsElementaryRegion D) : IsClosed D := by
  rcases hD with ⟨a, b, f, g, -, hf, hg, -, rfl⟩ | ⟨c, d, f, g, -, hf, hg, -, rfl⟩
  · exact isClosed_closedRegionBetween_Icc hf hg
  · exact (Homeomorph.prodComm (X := ℝ) (Y := ℝ)).isClosed_image.mpr
      (isClosed_closedRegionBetween_Icc hf hg)

/-- Every elementary region is compact. -/
theorem IsElementaryRegion.isCompact {D : Set (ℝ × ℝ)} (hD : IsElementaryRegion D) :
    IsCompact D := by
  rcases hD with ⟨a, b, f, g, hab, hf, hg, -, rfl⟩ | ⟨c, d, f, g, hcd, hf, hg, -, rfl⟩
  · exact isCompact_closedRegionBetween_Icc hab hf hg
  · exact (isCompact_closedRegionBetween_Icc hcd hf hg).image continuous_swap

/-- Every elementary region is measurable. -/
theorem IsElementaryRegion.measurableSet {D : Set (ℝ × ℝ)} (hD : IsElementaryRegion D) :
    MeasurableSet D :=
  hD.isClosed.measurableSet

/-- Every elementary region is simply connected. -/
theorem IsElementaryRegion.isSimplyConnected {D : Set (ℝ × ℝ)} (hD : IsElementaryRegion D) :
    IsSimplyConnected D := by
  rcases hD with ⟨a, b, f, g, hab, hf, -, hfg, rfl⟩ | ⟨c, d, f, g, hcd, hf, -, hfg, rfl⟩
  · have := contractibleSpace_closedRegionBetween_Icc hab hf hfg
    exact SimplyConnectedSpace.ofContractible _
  · have := contractibleSpace_closedRegionBetween_Icc hcd hf hfg
    have hsc : IsSimplyConnected (TauCeti.closedRegionBetween f g (Icc c d)) :=
      SimplyConnectedSpace.ofContractible _
    exact (Homeomorph.prodComm (X := ℝ) (Y := ℝ)).isSimplyConnected_image.mpr hsc

/-! ### Partial derivatives, normal vector, regularity, Jacobian determinant, and surface area -/

/-- The partial derivative `∂c/∂u` of a surface parametrization
`c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` within domain `D` at point `p`, defined as
`fderivWithin ℝ c D p (1, 0)`. -/
noncomputable def partialU (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderivWithin ℝ c D p (1, 0)

theorem partialU_def (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialU c D p = fderivWithin ℝ c D p (1, 0) := by
  rfl

/-- The partial derivative `∂c/∂v` of a surface parametrization
`c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` within domain `D` at point `p`, defined as
`fderivWithin ℝ c D p (0, 1)`. -/
noncomputable def partialV (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderivWithin ℝ c D p (0, 1)

theorem partialV_def (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialV c D p = fderivWithin ℝ c D p (0, 1) := by
  rfl

/-- The normal vector `(∂c/∂u) × (∂c/∂v)` of a surface parametrization `c` on domain `D` at `p`. -/
noncomputable def normalVec (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclidCross (partialU c D p) (partialV c D p)

theorem normalVec_def (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    normalVec c D p = euclidCross (partialU c D p) (partialV c D p) := by
  rfl

/-- The normal vector `(∂c/∂u) × (∂c/∂v)` is orthogonal to the `u`-tangent vector `∂c/∂u`. -/
@[simp]
theorem normalVec_orth_partialU (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : inner ℝ (normalVec c D p) (partialU c D p) = 0 :=
  inner_euclidCross_left _ _

/-- The normal vector `(∂c/∂u) × (∂c/∂v)` is orthogonal to the `v`-tangent vector `∂c/∂v`. -/
@[simp]
theorem normalVec_orth_partialV (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) : inner ℝ (normalVec c D p) (partialV c D p) = 0 :=
  inner_euclidCross_right _ _

/-- A surface parametrization `c` on `D` is regular if its normal vector `(∂c/∂u) × (∂c/∂v)`
is nonzero at every point of `D`. -/
def IsRegularParam (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, normalVec c D p ≠ 0

theorem isRegularParam_iff (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) :
    IsRegularParam c D ↔ ∀ p ∈ D, normalVec c D p ≠ 0 :=
  Iff.rfl

/-- The surface area `∬_D ‖(∂c/∂u) × (∂c/∂v)‖ du dv` of a parametrized surface `c` on `D`. -/
noncomputable def surfaceArea (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) : ℝ :=
  ∫ p in D, ‖normalVec c D p‖

theorem surfaceArea_def (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) :
    surfaceArea c D = ∫ p in D, ‖normalVec c D p‖ := by
  rfl

/-- The surface area is always nonnegative. -/
theorem surfaceArea_nonneg (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ)) :
    0 ≤ surfaceArea c D :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- The Jacobian determinant of a planar map `h : ℝ × ℝ → ℝ × ℝ` within `E` at `p`, defined as
the determinant of its Fréchet derivative `fderivWithin ℝ h E p`. -/
noncomputable def jacobianDet (h : ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  (fderivWithin ℝ h E p).det

theorem jacobianDet_def (h : ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    jacobianDet h E p = (fderivWithin ℝ h E p).det := by
  rfl

/-- Explicit `2 × 2` formula for the determinant of a continuous linear endomorphism of `ℝ × ℝ`. -/
theorem linearMap_det_prod_real (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  have hb0 : b 0 = (1, 0) := by
    ext <;> simp [b, LinearEquiv.finTwoArrow]
  have hb1 : b 1 = (0, 1) := by
    ext <;> simp [b, LinearEquiv.finTwoArrow]
  have hrep0 : ∀ v : ℝ × ℝ, b.repr v 0 = v.1 := fun v ↦ by
    simp [b, LinearEquiv.finTwoArrow]
  have hrep1 : ∀ v : ℝ × ℝ, b.repr v 1 = v.2 := fun v ↦ by
    simp [b, LinearEquiv.finTwoArrow]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, hrep0, hrep1]
  ring

/-- The Jacobian determinant in coordinates is
`(∂u/∂r)(∂v/∂t) - (∂v/∂r)(∂u/∂t)`. -/
theorem jacobianDet_eq_partials (h : ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    jacobianDet h E p =
      (fderivWithin ℝ h E p (1, 0)).1 * (fderivWithin ℝ h E p (0, 1)).2 -
      (fderivWithin ℝ h E p (1, 0)).2 * (fderivWithin ℝ h E p (0, 1)).1 :=
  linearMap_det_prod_real (fderivWithin ℝ h E p)

/-- Decomposition of a continuous linear map on `ℝ × ℝ` along `(1, 0)` and `(0, 1)`. -/
private theorem clm_prod_real_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ℝ × ℝ) →L[ℝ] F) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

/-- Chain rule for `partialU`: under differentiability and unique-derivative hypotheses,
`∂(c ∘ h)/∂r = (∂u/∂r) • (∂c/∂u) + (∂v/∂r) • (∂c/∂v)`. -/
theorem partialU_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh : DifferentiableWithinAt ℝ h E p) (hc : DifferentiableWithinAt ℝ c D (h p))
    (hmaps : MapsTo h E D) (hE : UniqueDiffWithinAt ℝ E p) :
    partialU (c ∘ h) E p =
      (fderivWithin ℝ h E p (1, 0)).1 • partialU c D (h p) +
      (fderivWithin ℝ h E p (1, 0)).2 • partialV c D (h p) := by
  rw [partialU_def, fderivWithin_comp p hc hh hmaps hE, ContinuousLinearMap.comp_apply,
    clm_prod_real_apply (fderivWithin ℝ c D (h p))]
  rfl

/-- Chain rule for `partialV`: under differentiability and unique-derivative hypotheses,
`∂(c ∘ h)/∂t = (∂u/∂t) • (∂c/∂u) + (∂v/∂t) • (∂c/∂v)`. -/
theorem partialV_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh : DifferentiableWithinAt ℝ h E p) (hc : DifferentiableWithinAt ℝ c D (h p))
    (hmaps : MapsTo h E D) (hE : UniqueDiffWithinAt ℝ E p) :
    partialV (c ∘ h) E p =
      (fderivWithin ℝ h E p (0, 1)).1 • partialU c D (h p) +
      (fderivWithin ℝ h E p (0, 1)).2 • partialV c D (h p) := by
  rw [partialV_def, fderivWithin_comp p hc hh hmaps hE, ContinuousLinearMap.comp_apply,
    clm_prod_real_apply (fderivWithin ℝ c D (h p))]
  rfl

/-- **Normal vector under reparametrization**: the normal vector of `c ∘ h` at `p` equals the
Jacobian determinant of `h` at `p` times the normal vector of `c` at `h p`. -/
theorem normalVec_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh : DifferentiableWithinAt ℝ h E p) (hc : DifferentiableWithinAt ℝ c D (h p))
    (hmaps : MapsTo h E D) (hE : UniqueDiffWithinAt ℝ E p) :
    normalVec (c ∘ h) E p = jacobianDet h E p • normalVec c D (h p) := by
  rw [normalVec_def, partialU_comp hh hc hmaps hE, partialV_comp hh hc hmaps hE]
  simp only [euclidCross_add_left, euclidCross_add_right, euclidCross_smul_left,
    euclidCross_smul_right, euclidCross_self, smul_zero, add_zero, zero_add]
  rw [euclidCross_anticomm (partialV c D (h p)) (partialU c D (h p)), smul_neg, smul_neg,
    smul_smul, smul_smul, add_comm, ← sub_eq_add_neg, ← sub_smul, ← normalVec_def,
    jacobianDet_eq_partials]
  congr 1
  ring

/-- **Regularity under reparametrization**: if `c` is regular on `D` and `h : E → D` is
differentiable with nonvanishing Jacobian determinant on `E`, then `c ∘ h` is regular on `E`. -/
theorem isRegularParam_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)}
    (hh : DifferentiableOn ℝ h E) (hc : DifferentiableOn ℝ c D)
    (hmaps : MapsTo h E D) (hE : UniqueDiffOn ℝ E)
    (hreg : IsRegularParam c D) (hjac : ∀ p ∈ E, jacobianDet h E p ≠ 0) :
    IsRegularParam (c ∘ h) E := by
  intro p hp
  rw [normalVec_comp (hh p hp) (hc (h p) (hmaps hp)) hmaps (hE p hp)]
  exact smul_ne_zero (hjac p hp) (hreg (h p) (hmaps hp))

/-- **Surface area invariance under reparametrization**: if `h` is a differentiable bijection
from a measurable unique-derivative domain `E` onto `D` and `c` is differentiable on `D`, then
`c ∘ h` on `E` and `c` on `D` have the same surface area. -/
theorem surfaceArea_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hE : UniqueDiffOn ℝ E)
    (hh : DifferentiableOn ℝ h E) (hc : DifferentiableOn ℝ c D)
    (hbij : BijOn h E D) :
    surfaceArea (c ∘ h) E = surfaceArea c D := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hmaps : MapsTo h E D := hbij.mapsTo
  have hfderiv : ∀ p ∈ E, HasFDerivWithinAt h (fderivWithin ℝ h E p) E p :=
    fun p hp ↦ (hh p hp).hasFDerivWithinAt
  have hcongr : EqOn (fun p ↦ ‖normalVec (c ∘ h) E p‖)
      (fun p ↦ |(fderivWithin ℝ h E p).det| • ‖normalVec c D (h p)‖) E := by
    intro p hp
    change ‖normalVec (c ∘ h) E p‖ = |(fderivWithin ℝ h E p).det| • ‖normalVec c D (h p)‖
    rw [normalVec_comp (hh p hp) (hc (h p) (hmaps hp)) hmaps (hE p hp), norm_smul,
      Real.norm_eq_abs, smul_eq_mul, jacobianDet_def]
  calc
    surfaceArea (c ∘ h) E
        = ∫ p in E, ‖normalVec (c ∘ h) E p‖ := rfl
    _ = ∫ p in E, |(fderivWithin ℝ h E p).det| • ‖normalVec c D (h p)‖ :=
        setIntegral_congr_fun hEm hcongr
    _ = ∫ q in h '' E, ‖normalVec c D q‖ :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hEm hfderiv hbij.injOn
          (fun q ↦ ‖normalVec c D q‖)).symm
    _ = surfaceArea c D := by
        rw [hbij.image_eq, surfaceArea_def]

/-- Combined regularity preservation and surface area invariance under `C¹` reparametrization
with nonvanishing Jacobian determinant. -/
theorem isRegularParam_and_surfaceArea_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hE : UniqueDiffOn ℝ E)
    (hh : DifferentiableOn ℝ h E) (hc : DifferentiableOn ℝ c D)
    (hbij : BijOn h E D) (hreg : IsRegularParam c D)
    (hjac : ∀ p ∈ E, jacobianDet h E p ≠ 0) :
    IsRegularParam (c ∘ h) E ∧ surfaceArea (c ∘ h) E = surfaceArea c D :=
  ⟨isRegularParam_comp hh hc hbij.mapsTo hE hreg hjac,
    surfaceArea_comp hEm hE hh hc hbij⟩

end Papers.arxiv_2409_16462
