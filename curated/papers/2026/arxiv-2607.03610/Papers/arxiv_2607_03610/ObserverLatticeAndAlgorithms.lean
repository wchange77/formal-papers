module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03610.QuotientDynamics
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Observer-Quotient Security: Observer Lattice, Quotient Fixed Points, and Finite Algorithms

Formalizes Sections 22, 23, and 24 of `main.tex`
(`arXiv:2607.03610v1`):

- Section 22 (`Lattice and Order Structure of Observers`): observer preorder (`ObserverPreorder`),
  common refinement under observer-class union and coarsening under intersection
  (`obsEquiv_union_iff`, `obsSetoid_union`, `obsQuotientPartition`, `obsQuotientPartition_union`),
  Markov post-processing closure (`postProcessChannel`, `postClosure`,
  `obsEquiv_postClosure_iff`), and observer-stable predicates with quotient factorization
  (`IsObserverStable`, `isObserverStable_iff_exists_quotientPred`).
- Section 23 (`Fixed Points on Quotient Lattices`): deterministic quotient compatibility and
  induced quotient dynamics (`IsDetQuotientCompatible`, `inducedQuotientMap`), quotient fixed
  points (`IsQuotientFixedPoint`), raw-to-quotient fixed-point implication
  (`rawFixedPoint_implies_quotientFixedPoint`), eventual periodicity and period-one fixedness on
  finite quotients (`finite_quotient_recurrence`), and Knaster-Tarski least/greatest fixed points
  for monotone observer-refinement operators (`monotone_observer_closure_fixedPoints`,
  `inflationary_observer_closure_lfp`, `finpartition_monotone_fixedPoints`).
- Section 24 (`Algorithmic Checking for Finite Systems`): exact finite observer signatures
  (`finiteObsSignature`, `obsEquiv_range_iff_finiteObsSignature_eq`, `initialObsPartition`), block
  transition vectors and compatibility testing (`blockTransitionVec`, `IsPartitionCompatible`,
  `finite_compatibility_test`), iterative partition refinement (`refinePartitionStep`,
  `refinePartitionIter`, `stableObsPartition`), strict cardinality increase and `(n - 1)`-step
  termination, and exact coarsest-compatible-refinement correctness
  (`correctness_stable_quotient_refinement`).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2607_03610

universe u v v₁ v₂ v₃

/-! ### Section 22: Lattice and Order Structure of Observers -/

section ObserverLattice

variable {X : Type u} [MeasurableSpace X]

/-- Preorder on observer classes: `ObserverPreorder Pi₁ Pi₂` (`Pi₁ ⪯ Pi₂`) holds when every
distinction made by `Pi₁` is also made by `Pi₂`, i.e., `ObsEquiv Pi₂ x x' → ObsEquiv Pi₁ x x'`. -/
def ObserverPreorder (Pi₁ : Set (ObserverChannel.{u, v₁} X))
    (Pi₂ : Set (ObserverChannel.{u, v₂} X)) : Prop :=
  ∀ x x' : X, ObsEquiv Pi₂ x x' → ObsEquiv Pi₁ x x'

/-- Definitional unfolding of `ObserverPreorder`. -/
theorem observerPreorder_def (Pi₁ : Set (ObserverChannel.{u, v₁} X))
    (Pi₂ : Set (ObserverChannel.{u, v₂} X)) :
    ObserverPreorder Pi₁ Pi₂ = (∀ x x' : X, ObsEquiv Pi₂ x x' → ObsEquiv Pi₁ x x') := by rfl

/-- Characterization of `ObserverPreorder` via `ObsEquiv`. -/
@[simp, grind =]
theorem observerPreorder_iff {Pi₁ : Set (ObserverChannel.{u, v₁} X)}
    {Pi₂ : Set (ObserverChannel.{u, v₂} X)} :
    ObserverPreorder Pi₁ Pi₂ ↔ ∀ x x' : X, ObsEquiv Pi₂ x x' → ObsEquiv Pi₁ x x' := by rfl

/-- `ObserverPreorder Pi₁ Pi₂` holds if and only if `obsSetoid Pi₂` refines `obsSetoid Pi₁`. -/
theorem observerPreorder_iff_obsSetoid_le (Pi₁ : Set (ObserverChannel.{u, v₁} X))
    (Pi₂ : Set (ObserverChannel.{u, v₂} X)) :
    ObserverPreorder Pi₁ Pi₂ ↔ obsSetoid Pi₂ ≤ obsSetoid Pi₁ := by rfl

/-- Reflexivity of `ObserverPreorder`. -/
@[refl]
theorem observerPreorder_refl (Pi : Set (ObserverChannel.{u, v} X)) : ObserverPreorder Pi Pi :=
  fun _ _ h ↦ h

/-- Transitivity of `ObserverPreorder`. -/
@[trans]
theorem observerPreorder_trans {Pi₁ : Set (ObserverChannel.{u, v₁} X)}
    {Pi₂ : Set (ObserverChannel.{u, v₂} X)} {Pi₃ : Set (ObserverChannel.{u, v₃} X)}
    (h₁₂ : ObserverPreorder Pi₁ Pi₂) (h₂₃ : ObserverPreorder Pi₂ Pi₃) :
    ObserverPreorder Pi₁ Pi₃ :=
  fun x x' h ↦ h₁₂ x x' (h₂₃ x x' h)

/-- Subset inclusion between observer classes implies `ObserverPreorder`. -/
theorem observerPreorder_of_subset {Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)}
    (h : Pi₁ ⊆ Pi₂) : ObserverPreorder Pi₁ Pi₂ := by
  intro x x' hxx'
  rw [obsEquiv_iff] at hxx' ⊢
  exact fun π hπ ↦ hxx' π (h hπ)

/-- **Union refines**: observer equivalence under `Pi₁ ∪ Pi₂` holds if and only if observer
equivalence holds under both `Pi₁` and `Pi₂`. -/
theorem obsEquiv_union_iff {Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)} {x x' : X} :
    ObsEquiv (Pi₁ ∪ Pi₂) x x' ↔ ObsEquiv Pi₁ x x' ∧ ObsEquiv Pi₂ x x' := by
  simp only [obsEquiv_iff, Set.mem_union, or_imp, forall_and]

/-- The observer setoid of `Pi₁ ∪ Pi₂` is the infimum (common refinement) of `obsSetoid Pi₁` and
`obsSetoid Pi₂`. -/
theorem obsSetoid_union (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    obsSetoid (Pi₁ ∪ Pi₂) = obsSetoid Pi₁ ⊓ obsSetoid Pi₂ := by
  ext x x'; exact obsEquiv_union_iff

/-- Left upper-bound law for union in `ObserverPreorder`. -/
theorem observerPreorder_union_left (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    ObserverPreorder Pi₁ (Pi₁ ∪ Pi₂) := observerPreorder_of_subset Set.subset_union_left

/-- Right upper-bound law for union in `ObserverPreorder`. -/
theorem observerPreorder_union_right (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    ObserverPreorder Pi₂ (Pi₁ ∪ Pi₂) := observerPreorder_of_subset Set.subset_union_right

/-- Least-upper-bound property of union in `ObserverPreorder`. -/
theorem observerPreorder_union_iff {Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)}
    {Pi₃ : Set (ObserverChannel.{u, v₁} X)} :
    ObserverPreorder (Pi₁ ∪ Pi₂) Pi₃ ↔
      ObserverPreorder Pi₁ Pi₃ ∧ ObserverPreorder Pi₂ Pi₃ := by
  simp only [observerPreorder_iff, obsEquiv_union_iff, forall_and]

/-- **Intersection coarsens** (left): `Pi₁ ∩ Pi₂` is coarser than `Pi₁` in `ObserverPreorder`. -/
theorem observerPreorder_inter_left (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    ObserverPreorder (Pi₁ ∩ Pi₂) Pi₁ := observerPreorder_of_subset Set.inter_subset_left

/-- **Intersection coarsens** (right): `Pi₁ ∩ Pi₂` is coarser than `Pi₂` in `ObserverPreorder`. -/
theorem observerPreorder_inter_right (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    ObserverPreorder (Pi₁ ∩ Pi₂) Pi₂ := observerPreorder_of_subset Set.inter_subset_right

/-- Either `Pi₁`-equivalence or `Pi₂`-equivalence implies `(Pi₁ ∩ Pi₂)`-equivalence. -/
theorem obsEquiv_inter_of_or {Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)} {x x' : X}
    (h : ObsEquiv Pi₁ x x' ∨ ObsEquiv Pi₂ x x') : ObsEquiv (Pi₁ ∩ Pi₂) x x' :=
  h.elim (observerPreorder_inter_left Pi₁ Pi₂ x x') (observerPreorder_inter_right Pi₁ Pi₂ x x')

/-- The supremum of `obsSetoid Pi₁` and `obsSetoid Pi₂` refines `obsSetoid (Pi₁ ∩ Pi₂)`. -/
theorem obsSetoid_sup_le_inter (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    obsSetoid Pi₁ ⊔ obsSetoid Pi₂ ≤ obsSetoid (Pi₁ ∩ Pi₂) :=
  sup_le (observerPreorder_inter_left Pi₁ Pi₂) (observerPreorder_inter_right Pi₁ Pi₂)

/-- Finite partition of `Finset.univ : Finset X` induced by exact observer equivalence. -/
noncomputable def obsQuotientPartition [Fintype X] [DecidableEq X]
    (Pi : Set (ObserverChannel.{u, v} X)) : Finpartition (Finset.univ : Finset X) :=
  let _ : DecidableRel (obsSetoid Pi).r := Classical.decRel (obsSetoid Pi).r
  Finpartition.ofSetoid (obsSetoid Pi)

/-- Definitional unfolding of `obsQuotientPartition`. -/
theorem obsQuotientPartition_def [Fintype X] [DecidableEq X]
    (Pi : Set (ObserverChannel.{u, v} X)) :
    obsQuotientPartition Pi =
      (let _ : DecidableRel (obsSetoid Pi).r := Classical.decRel (obsSetoid Pi).r
       Finpartition.ofSetoid (obsSetoid Pi)) := by rfl

/-- Membership in the `obsQuotientPartition` block of `x` characterizes `ObsEquiv Pi x x'`. -/
@[simp, grind =]
theorem mem_part_obsQuotientPartition_iff [Fintype X] [DecidableEq X]
    {Pi : Set (ObserverChannel.{u, v} X)} {x x' : X} :
    x' ∈ (obsQuotientPartition Pi).part x ↔ ObsEquiv Pi x x' := by
  let _ : DecidableRel (obsSetoid Pi).r := Classical.decRel (obsSetoid Pi).r
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := obsSetoid Pi) (a := x) (b := x')

/-- Equality of blocks in `obsQuotientPartition Pi` characterizes `ObsEquiv Pi x x'`. -/
@[simp, grind =]
theorem part_obsQuotientPartition_eq_iff [Fintype X] [DecidableEq X]
    {Pi : Set (ObserverChannel.{u, v} X)} {x x' : X} :
    (obsQuotientPartition Pi).part x = (obsQuotientPartition Pi).part x' ↔
      ObsEquiv Pi x x' := by
  rw [← (obsQuotientPartition Pi).mem_part_iff_part_eq_part (mem_univ x) (mem_univ x'),
    mem_part_obsQuotientPartition_iff]
  exact ⟨obsEquiv_symm, obsEquiv_symm⟩

/-- On a finite state space, `ObserverPreorder Pi₁ Pi₂` holds if and only if
`obsQuotientPartition Pi₂` refines `obsQuotientPartition Pi₁`. -/
theorem observerPreorder_iff_obsQuotientPartition_le [Fintype X] [DecidableEq X]
    (Pi₁ : Set (ObserverChannel.{u, v₁} X)) (Pi₂ : Set (ObserverChannel.{u, v₂} X)) :
    ObserverPreorder Pi₁ Pi₂ ↔ obsQuotientPartition Pi₂ ≤ obsQuotientPartition Pi₁ := by
  rw [Finpartition.le_iff_forall_part_subset, observerPreorder_iff]
  exact ⟨fun h x x' hx' ↦ mem_part_obsQuotientPartition_iff.mpr
      (h x x' (mem_part_obsQuotientPartition_iff.mp hx')),
    fun h x x' hxx' ↦ mem_part_obsQuotientPartition_iff.mp
      (h x (mem_part_obsQuotientPartition_iff.mpr hxx'))⟩

/-- On a finite state space, the observer partition of `Pi₁ ∪ Pi₂` equals the lattice infimum
(common refinement) of the observer partitions of `Pi₁` and `Pi₂`. -/
theorem obsQuotientPartition_union [Fintype X] [DecidableEq X]
    (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    obsQuotientPartition (Pi₁ ∪ Pi₂) =
      obsQuotientPartition Pi₁ ⊓ obsQuotientPartition Pi₂ := by
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  ext x'
  rw [Finpartition.part_inf, Finset.mem_inter, mem_part_obsQuotientPartition_iff,
    mem_part_obsQuotientPartition_iff, mem_part_obsQuotientPartition_iff, obsEquiv_union_iff]

/-- On a finite state space, `obsQuotientPartition (Pi₁ ∩ Pi₂)` coarsens both
`obsQuotientPartition Pi₁` and `obsQuotientPartition Pi₂`. -/
theorem obsQuotientPartition_le_inter [Fintype X] [DecidableEq X]
    (Pi₁ Pi₂ : Set (ObserverChannel.{u, v} X)) :
    obsQuotientPartition Pi₁ ≤ obsQuotientPartition (Pi₁ ∩ Pi₂) ∧
      obsQuotientPartition Pi₂ ≤ obsQuotientPartition (Pi₁ ∩ Pi₂) :=
  ⟨(observerPreorder_iff_obsQuotientPartition_le _ _).mp (observerPreorder_inter_left Pi₁ Pi₂),
    (observerPreorder_iff_obsQuotientPartition_le _ _).mp (observerPreorder_inter_right Pi₁ Pi₂)⟩

/-- Observer channel obtained by post-processing `π` with a kernel `R : Kernel π.Out Out'`. -/
@[expose] noncomputable def postProcessChannel (π : ObserverChannel.{u, v} X)
    {Out' : Type v} [MeasurableSpace Out'] (R : Kernel π.Out Out') :
    ObserverChannel.{u, v} X where
  Out := Out'
  kernel := R ∘ₖ π.kernel

/-- Definitional unfolding of `postProcessChannel`. -/
theorem postProcessChannel_def (π : ObserverChannel.{u, v} X)
    {Out' : Type v} [MeasurableSpace Out'] (R : Kernel π.Out Out') :
    postProcessChannel π R = { Out := Out', kernel := R ∘ₖ π.kernel } := by rfl

/-- Pointwise evaluation of `postProcessChannel` via kernel bind. -/
@[simp, grind =]
theorem postProcessChannel_kernel_apply (π : ObserverChannel.{u, v} X)
    {Out' : Type v} [MeasurableSpace Out'] (R : Kernel π.Out Out') (x : X) :
    (postProcessChannel π R).kernel x = (π.kernel x).bind R :=
  Kernel.comp_apply R π.kernel x

/-- Post-processing closure `Post(Pi)` of an observer class `Pi`: all observer channels obtained
by composing an element `π ∈ Pi` with a Markov post-processing kernel `R`. -/
def postClosure (Pi : Set (ObserverChannel.{u, v} X)) : Set (ObserverChannel.{u, v} X) :=
  {π' | ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out, IsMarkovKernel R ∧ π'.kernel = R ∘ₖ π.kernel}

/-- Definitional unfolding of `postClosure`. -/
theorem postClosure_def (Pi : Set (ObserverChannel.{u, v} X)) :
    postClosure Pi =
      {π' | ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out,
        IsMarkovKernel R ∧ π'.kernel = R ∘ₖ π.kernel} := by rfl

/-- Membership characterization for `postClosure`. -/
@[simp, grind =]
theorem mem_postClosure_iff {Pi : Set (ObserverChannel.{u, v} X)}
    {π' : ObserverChannel.{u, v} X} :
    π' ∈ postClosure Pi ↔
      ∃ π ∈ Pi, ∃ R : Kernel π.Out π'.Out, IsMarkovKernel R ∧ π'.kernel = R ∘ₖ π.kernel := by
  rfl

/-- Every channel `π ∈ Pi` belongs to its Markov post-processing closure `postClosure Pi`. -/
theorem subset_postClosure (Pi : Set (ObserverChannel.{u, v} X)) : Pi ⊆ postClosure Pi :=
  fun π hπ ↦ ⟨π, hπ, Kernel.id, inferInstance, (Kernel.id_comp π.kernel).symm⟩

/-- Post-processing a channel in `Pi` by a Markov kernel yields a channel in `postClosure Pi`. -/
theorem postProcessChannel_mem_postClosure {Pi : Set (ObserverChannel.{u, v} X)}
    {π : ObserverChannel.{u, v} X} (hπ : π ∈ Pi) {Out' : Type v} [MeasurableSpace Out']
    (R : Kernel π.Out Out') [hR : IsMarkovKernel R] :
    postProcessChannel π R ∈ postClosure Pi :=
  ⟨π, hπ, R, hR, rfl⟩

/-- Markov post-processing closure preserves `IsMarkovObserverClass`. -/
theorem isMarkovObserverClass_postClosure {Pi : Set (ObserverChannel.{u, v} X)}
    (hPi : IsMarkovObserverClass Pi) : IsMarkovObserverClass (postClosure Pi) := by
  rw [isMarkovObserverClass_iff] at hPi ⊢
  rintro π' ⟨π, hπ, R, _, hker⟩
  have _ : IsMarkovKernel π.kernel := hPi π hπ
  rw [hker]; infer_instance

/-- **Post-processing closure leaves the quotient unchanged**: exact observer equivalence under
`Pi` coincides with exact observer equivalence under `postClosure Pi`. -/
theorem obsEquiv_postClosure_iff {Pi : Set (ObserverChannel.{u, v} X)} {x x' : X} :
    ObsEquiv Pi x x' ↔ ObsEquiv (postClosure Pi) x x' := by
  refine ⟨fun h ↦ ?_, observerPreorder_of_subset (subset_postClosure Pi) x x'⟩
  rw [obsEquiv_iff] at h ⊢
  rintro π' ⟨π, hπ, R, _, hker⟩
  rw [hker, Kernel.comp_apply, Kernel.comp_apply, h π hπ]

/-- The observer setoid of `postClosure Pi` equals `obsSetoid Pi`. -/
@[simp]
theorem obsSetoid_postClosure (Pi : Set (ObserverChannel.{u, v} X)) :
    obsSetoid (postClosure Pi) = obsSetoid Pi := by
  ext x x'; exact obsEquiv_postClosure_iff.symm

/-- A state predicate `P : X → Prop` is observer-stable under `Pi` if `ObsEquiv Pi x x'` and
`P x` imply `P x'`. -/
def IsObserverStable (Pi : Set (ObserverChannel.{u, v} X)) (P : X → Prop) : Prop :=
  ∀ x x' : X, ObsEquiv Pi x x' → P x → P x'

/-- Definitional unfolding of `IsObserverStable`. -/
theorem isObserverStable_def (Pi : Set (ObserverChannel.{u, v} X)) (P : X → Prop) :
    IsObserverStable Pi P = (∀ x x' : X, ObsEquiv Pi x x' → P x → P x') := by rfl

/-- Characterization of `IsObserverStable`. -/
@[simp, grind =]
theorem isObserverStable_iff {Pi : Set (ObserverChannel.{u, v} X)} {P : X → Prop} :
    IsObserverStable Pi P ↔ ∀ x x' : X, ObsEquiv Pi x x' → P x → P x' := by rfl

/-- An observer-stable predicate takes equal truth values on `Pi`-equivalent states. -/
theorem IsObserverStable.iff_of_obsEquiv {Pi : Set (ObserverChannel.{u, v} X)} {P : X → Prop}
    (hP : IsObserverStable Pi P) {x x' : X} (hxx' : ObsEquiv Pi x x') : P x ↔ P x' :=
  ⟨hP x x' hxx', hP x' x (obsEquiv_symm hxx')⟩

/-- **Quotient factorization of stable predicates**: `P` is observer-stable under `Pi` if and only
if `P` factors through `quotientMap Pi` via a predicate `Pbar` on `ObsQuotient X Pi`. -/
theorem isObserverStable_iff_exists_quotientPred (Pi : Set (ObserverChannel.{u, v} X))
    (P : X → Prop) :
    IsObserverStable Pi P ↔ ∃ Pbar : ObsQuotient X Pi → Prop, P = Pbar ∘ quotientMap Pi := by
  refine ⟨fun hP ↦ ⟨Quotient.lift P (fun _ _ h ↦ propext (hP.iff_of_obsEquiv h)), rfl⟩, ?_⟩
  rintro ⟨Pbar, rfl⟩ x x' hxx' hx
  have hq : quotientMap Pi x = quotientMap Pi x' := (quotientMap_eq_iff Pi x x').mpr hxx'
  simpa only [Function.comp_apply, ← hq] using hx

end ObserverLattice

/-! ### Section 23: Fixed Points on Quotient Lattices -/

section QuotientFixedPoints

variable {X : Type u} [MeasurableSpace X]

/-- Deterministic quotient compatibility: a transition map `T : X → X` preserves exact observer
equivalence under `Pi`. -/
def IsDetQuotientCompatible (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) : Prop :=
  ∀ x x' : X, ObsEquiv Pi x x' → ObsEquiv Pi (T x) (T x')

/-- Definitional unfolding of `IsDetQuotientCompatible`. -/
theorem isDetQuotientCompatible_def (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X) :
    IsDetQuotientCompatible Pi T =
      (∀ x x' : X, ObsEquiv Pi x x' → ObsEquiv Pi (T x) (T x')) := by rfl

/-- Characterization of `IsDetQuotientCompatible`. -/
@[simp, grind =]
theorem isDetQuotientCompatible_iff {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X} :
    IsDetQuotientCompatible Pi T ↔
      ∀ x x' : X, ObsEquiv Pi x x' → ObsEquiv Pi (T x) (T x') := by rfl

/-- Any `Pi`-compatible measurable deterministic map induces a `Pi`-compatible deterministic
Markov kernel. -/
theorem IsDetQuotientCompatible.isQuotientCompatible_deterministic
    {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X}
    (hT : IsDetQuotientCompatible Pi T) (hm : Measurable T) :
    IsQuotientCompatible Pi (Kernel.deterministic T hm) := by
  rw [isQuotientCompatible_iff]
  intro x x' hxx'
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_quotientMap Pi),
    Measure.map_dirac' (measurable_quotientMap Pi),
    (quotientMap_eq_iff Pi _ _).mpr (hT x x' hxx')]

/-- Induced deterministic quotient dynamics `T̄ : ObsQuotient X Pi → ObsQuotient X Pi` for a
`Pi`-compatible deterministic transition `T : X → X`. -/
def inducedQuotientMap (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X)
    (hT : IsDetQuotientCompatible Pi T) : ObsQuotient X Pi → ObsQuotient X Pi :=
  Quotient.lift (fun x ↦ quotientMap Pi (T x))
    (fun x x' hxx' ↦ (quotientMap_eq_iff Pi (T x) (T x')).mpr (hT x x' hxx'))

/-- Pointwise evaluation of `inducedQuotientMap` on quotient classes `quotientMap Pi x`. -/
@[simp, grind =]
theorem inducedQuotientMap_apply (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X)
    (hT : IsDetQuotientCompatible Pi T) (x : X) :
    inducedQuotientMap Pi T hT (quotientMap Pi x) = quotientMap Pi (T x) := by rfl

/-- Iterates of `inducedQuotientMap` commute with `quotientMap Pi`. -/
@[simp]
theorem inducedQuotientMap_iterate_apply (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X)
    (hT : IsDetQuotientCompatible Pi T) (n : ℕ) (x : X) :
    (inducedQuotientMap Pi T hT)^[n] (quotientMap Pi x) = quotientMap Pi (T^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, inducedQuotientMap_apply, ih]

/-- A quotient class `Q : ObsQuotient X Pi` is a quotient fixed point of `T : X → X` when some
representative `x` of `Q` satisfies `quotientMap Pi (T x) = quotientMap Pi x`. -/
def IsQuotientFixedPoint (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X)
    (Q : ObsQuotient X Pi) : Prop :=
  ∃ x : X, quotientMap Pi x = Q ∧ quotientMap Pi (T x) = quotientMap Pi x

/-- Definitional unfolding of `IsQuotientFixedPoint`. -/
theorem isQuotientFixedPoint_def (Pi : Set (ObserverChannel.{u, v} X)) (T : X → X)
    (Q : ObsQuotient X Pi) :
    IsQuotientFixedPoint Pi T Q =
      (∃ x : X, quotientMap Pi x = Q ∧ quotientMap Pi (T x) = quotientMap Pi x) := by rfl

/-- Characterization of `IsQuotientFixedPoint`. -/
@[simp, grind =]
theorem isQuotientFixedPoint_iff {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X}
    {Q : ObsQuotient X Pi} :
    IsQuotientFixedPoint Pi T Q ↔
      ∃ x : X, quotientMap Pi x = Q ∧ quotientMap Pi (T x) = quotientMap Pi x := by rfl

/-- For a quotient-compatible deterministic map `T`, `Q` is a quotient fixed point if and only if
every representative `x` of `Q` satisfies `quotientMap Pi (T x) = quotientMap Pi x`. -/
theorem isQuotientFixedPoint_iff_forall_rep {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X}
    (hT : IsDetQuotientCompatible Pi T) (Q : ObsQuotient X Pi) :
    IsQuotientFixedPoint Pi T Q ↔
      ∀ x : X, quotientMap Pi x = Q → quotientMap Pi (T x) = quotientMap Pi x := by
  refine ⟨?_, fun h ↦ let ⟨x₀, hx₀⟩ := surjective_quotientMap Pi Q; ⟨x₀, hx₀, hx₀ ▸ h x₀ hx₀⟩⟩
  rintro ⟨x₀, rfl, hfix⟩ x hx
  rw [(quotientMap_eq_iff Pi _ _).mpr (hT x x₀ ((quotientMap_eq_iff Pi x x₀).mp hx)), hfix, hx]

/-- For a quotient-compatible deterministic map `T`, `Q` is a quotient fixed point if and only if
`Q` is a fixed point of `inducedQuotientMap Pi T hT`. -/
theorem isQuotientFixedPoint_iff_inducedQuotientMap_eq {Pi : Set (ObserverChannel.{u, v} X)}
    {T : X → X} (hT : IsDetQuotientCompatible Pi T) {Q : ObsQuotient X Pi} :
    IsQuotientFixedPoint Pi T Q ↔ inducedQuotientMap Pi T hT Q = Q := by
  induction Q using Quotient.inductionOn with
  | h x =>
    change IsQuotientFixedPoint Pi T (quotientMap Pi x) ↔
      inducedQuotientMap Pi T hT (quotientMap Pi x) = quotientMap Pi x
    rw [inducedQuotientMap_apply, isQuotientFixedPoint_iff_forall_rep hT]
    exact ⟨fun h ↦ h x rfl, fun hx y hy ↦ by
      rw [(quotientMap_eq_iff Pi _ _).mpr (hT y x ((quotientMap_eq_iff Pi y x).mp hy)), hx, hy]⟩

/-- **Raw fixed point implies quotient fixed point**: if `T x = x`, then `ObsEquiv Pi (T x) x`
holds and `quotientMap Pi x` is a quotient fixed point of `T`. -/
theorem rawFixedPoint_implies_quotientFixedPoint {Pi : Set (ObserverChannel.{u, v} X)}
    {T : X → X} {x : X} (hx : T x = x) :
    ObsEquiv Pi (T x) x ∧ IsQuotientFixedPoint Pi T (quotientMap Pi x) := by
  refine ⟨?_, x, rfl, congrArg (quotientMap Pi) hx⟩
  rw [hx]

/-- If `T x = x` and `T` is `Pi`-compatible, `inducedQuotientMap Pi T hT` fixes
`quotientMap Pi x`. -/
theorem inducedQuotientMap_eq_of_rawFixedPoint {Pi : Set (ObserverChannel.{u, v} X)}
    {T : X → X} (hT : IsDetQuotientCompatible Pi T) {x : X} (hx : T x = x) :
    inducedQuotientMap Pi T hT (quotientMap Pi x) = quotientMap Pi x := by
  rw [inducedQuotientMap_apply, hx]

/-- A deterministic hidden continuation at `x` yields a quotient fixed point `quotientMap Pi x`
whose representative `x` is not a raw fixed point of `T`. -/
theorem quotientFixedPoint_not_raw_of_hasDetHiddenContinuation
    {Pi : Set (ObserverChannel.{u, v} X)} {T : X → X} {x : X}
    (h : HasDetHiddenContinuation Pi T x) :
    IsQuotientFixedPoint Pi T (quotientMap Pi x) ∧ T x ≠ x := by
  rw [hasDetHiddenContinuation_iff] at h
  exact ⟨⟨x, rfl, (quotientMap_eq_iff Pi _ _).mpr h.2⟩, h.1⟩

/-- **Finite quotient recurrence gives quotient fixedness**: for any quotient-compatible
deterministic map `T : X → X` on a finite quotient `ObsQuotient X Pi`, every quotient trajectory
eventually enters a periodic orbit of positive period `p`, and when `p = 1` the reached class is a
quotient fixed point. -/
theorem finite_quotient_recurrence (Pi : Set (ObserverChannel.{u, v} X))
    [Finite (ObsQuotient X Pi)] {T : X → X} (hT : IsDetQuotientCompatible Pi T)
    (q : ObsQuotient X Pi) :
    (∃ k p : ℕ, 0 < p ∧
      (inducedQuotientMap Pi T hT)^[k + p] q = (inducedQuotientMap Pi T hT)^[k] q ∧
      ∀ m : ℕ, (inducedQuotientMap Pi T hT)^[k + m + p] q =
        (inducedQuotientMap Pi T hT)^[k + m] q) ∧
    (∀ k : ℕ, (inducedQuotientMap Pi T hT)^[k + 1] q = (inducedQuotientMap Pi T hT)^[k] q →
      IsQuotientFixedPoint Pi T ((inducedQuotientMap Pi T hT)^[k] q)) := by
  let Tbar := inducedQuotientMap Pi T hT
  have hper : ∀ k p : ℕ, Tbar^[k + p] q = Tbar^[k] q →
      ∀ m : ℕ, Tbar^[k + m + p] q = Tbar^[k + m] q := fun k p hkp m ↦ by
    rw [show k + m + p = m + (k + p) by omega, show k + m = m + k by omega,
      Function.iterate_add_apply, hkp, ← Function.iterate_add_apply]
  refine ⟨?_, fun k hk1 ↦ (isQuotientFixedPoint_iff_inducedQuotientMap_eq hT).mpr
    (by simpa only [Function.iterate_succ_apply'] using hk1)⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ Tbar^[n] q)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · refine ⟨i, j - i, Nat.sub_pos_of_lt hlt, ?_, hper i (j - i) ?_⟩ <;>
      simpa only [Nat.add_sub_cancel' hlt.le] using heq.symm
  · exact absurd rfl hij
  · refine ⟨j, i - j, Nat.sub_pos_of_lt hgt, ?_, hper j (i - j) ?_⟩ <;>
      simpa only [Nat.add_sub_cancel' hgt.le] using heq

end QuotientFixedPoints

section PartitionFixedPoints

variable {X : Type u}

/-- **Monotone observer closure fixed point**: on the complete lattice `Setoid.Partitions X` of
partitions ordered by refinement, every monotone operator `F : Setoid.Partitions X →o
Setoid.Partitions X` possesses a least fixed point `F.lfp` and a greatest fixed point `F.gfp`. -/
theorem monotone_observer_closure_fixedPoints (F : Setoid.Partitions X →o Setoid.Partitions X) :
    IsLeast (Function.fixedPoints F) F.lfp ∧
      IsGreatest (Function.fixedPoints F) F.gfp ∧
      F.lfp ≤ F.gfp :=
  ⟨⟨F.map_lfp, fun _ hP ↦ F.lfp_le_fixed hP⟩,
    ⟨F.map_gfp, fun _ hP ↦ F.le_gfp hP.symm.le⟩, F.lfp_le_gfp⟩

/-- Connection of monotone inflationary and refinement (deflationary) partition operators with
`Order.closureFixedPoint` and `Order.interiorFixedPoint`: an inflationary operator's closure from
`⊥` equals `OrderHom.lfp`, and a refinement operator's dual closure from `⊥` (equivalently
interior from `⊤`) equals `OrderHom.gfp`, the coarsest fixed point in the refinement order `≤`. -/
theorem inflationary_observer_closure_lfp
    {F_inf F_ref : Setoid.Partitions X → Setoid.Partitions X}
    (hinf : Order.IsInflationaryOperator F_inf)
    (href : Order.IsDeflationaryOperator F_ref) :
    Order.closureFixedPoint F_inf ⊥ = hinf.toOrderHom.lfp ∧
      Order.interiorFixedPoint F_ref ⊤ = href.toOrderHom.gfp ∧
      OrderDual.ofDual
        (Order.closureFixedPoint (OrderDual.toDual ∘ F_ref ∘ OrderDual.ofDual) ⊥) =
          href.toOrderHom.gfp := by
  have hdual : OrderDual.ofDual
      (Order.closureFixedPoint (OrderDual.toDual ∘ F_ref ∘ OrderDual.ofDual)
        (OrderDual.toDual (⊤ : Setoid.Partitions X))) =
      Order.interiorFixedPoint F_ref ⊤ :=
    (Order.interiorFixedPoint_eq_ofDual F_ref ⊤).symm
  exact ⟨hinf.closureFixedPoint_bot_eq_lfp, href.interiorFixedPoint_top_eq_gfp,
    hdual.trans href.interiorFixedPoint_top_eq_gfp⟩

/-- Order isomorphism between `Finpartition (Finset.univ : Finset X)` and `Setoid X` on a finite
state space. -/
noncomputable def finpartitionOrderIsoSetoid [Fintype X] [DecidableEq X] :
    Finpartition (Finset.univ : Finset X) ≃o Setoid X where
  toFun P := Setoid.ker P.part
  invFun r :=
    let _ : DecidableRel r.r := Classical.decRel r.r
    Finpartition.ofSetoid r
  left_inv P := by
    let _ : DecidableRel (Setoid.ker P.part).r := Classical.decRel (Setoid.ker P.part).r
    refine Finpartition.ext_of_part fun x _ ↦ ?_
    ext y
    rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
      ← P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ y), Finpartition.mem_part_comm]
  right_inv r := by
    let _ : DecidableRel r.r := Classical.decRel r.r
    ext x y
    rw [Setoid.ker_def, ← (Finpartition.ofSetoid r).mem_part_iff_part_eq_part
      (mem_univ x) (mem_univ y), Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨r.symm', r.symm'⟩
  map_rel_iff' {P Q} := by
    rw [Finpartition.le_iff_forall_part_subset]
    exact ⟨fun h x y hy ↦ (Q.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr
        (h (((P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mp hy).symm)).symm,
      fun h x y hxy ↦ ((Q.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mp
        (h x ((P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr hxy.symm))).symm⟩

/-- Order isomorphism from `Finpartition (Finset.univ : Finset X)` to `Setoid.Partitions X`. -/
noncomputable def finpartitionOrderIsoPartitions [Fintype X] [DecidableEq X] :
    Finpartition (Finset.univ : Finset X) ≃o Setoid.Partitions X :=
  finpartitionOrderIsoSetoid.trans (Setoid.Partition.orderIso X)

/-- On a finite state space, every monotone operator on `Finpartition (Finset.univ : Finset X)`
possesses a least fixed point and a greatest fixed point. -/
theorem finpartition_monotone_fixedPoints [Fintype X] [DecidableEq X]
    (F : Finpartition (Finset.univ : Finset X) →o Finpartition (Finset.univ : Finset X)) :
    ∃ P_least P_greatest : Finpartition (Finset.univ : Finset X),
      IsLeast (Function.fixedPoints F) P_least ∧
        IsGreatest (Function.fixedPoints F) P_greatest ∧ P_least ≤ P_greatest := by
  let e := finpartitionOrderIsoPartitions (X := X)
  let F' : Setoid.Partitions X →o Setoid.Partitions X :=
    ⟨fun p ↦ e (F (e.symm p)), fun _ _ h ↦ e.monotone (F.monotone (e.symm.monotone h))⟩
  have hfix : ∀ P, F P = P ↔ F' (e P) = e P := fun P ↦ by
    change (F P = P) ↔ (e (F (e.symm (e P))) = e P)
    rw [e.symm_apply_apply]; exact ⟨congrArg e, fun h ↦ e.injective h⟩
  refine ⟨e.symm F'.lfp, e.symm F'.gfp, ?_, ?_, e.symm.monotone F'.lfp_le_gfp⟩
  · refine ⟨(hfix _).mpr (by simpa only [e.apply_symm_apply] using F'.map_lfp), fun P hP ↦ ?_⟩
    rw [← e.symm_apply_apply P]; exact e.symm.monotone (F'.lfp_le_fixed ((hfix P).mp hP))
  · refine ⟨(hfix _).mpr (by simpa only [e.apply_symm_apply] using F'.map_gfp), fun P hP ↦ ?_⟩
    rw [← e.symm_apply_apply P]; exact e.symm.monotone (F'.le_gfp ((hfix P).mp hP).symm.le)

end PartitionFixedPoints

/-! ### Section 24: Algorithmic Checking for Finite Systems -/

section FiniteSignatures

variable {X : Type u} [MeasurableSpace X]

/-- Exact finite observer signature `σ(x) = (π₁(· | x), ..., π_m(· | x))` for a finite tuple of
observer channels `π_vec : Fin m → ObserverChannel X`. -/
def finiteObsSignature {m : ℕ} (π_vec : Fin m → ObserverChannel.{u, v} X) (x : X) :
    (i : Fin m) → Measure (π_vec i).Out := fun i ↦ (π_vec i).kernel x

/-- Definitional unfolding of `finiteObsSignature`. -/
theorem finiteObsSignature_def {m : ℕ} (π_vec : Fin m → ObserverChannel.{u, v} X) :
    finiteObsSignature π_vec = fun x i ↦ (π_vec i).kernel x := by rfl

/-- Coordinatewise evaluation of `finiteObsSignature`. -/
@[simp, grind =]
theorem finiteObsSignature_apply {m : ℕ} (π_vec : Fin m → ObserverChannel.{u, v} X)
    (x : X) (i : Fin m) : finiteObsSignature π_vec x i = (π_vec i).kernel x := by rfl

/-- **Signature construction**: exact observer equivalence under `Set.range π_vec` holds if and
only if `finiteObsSignature π_vec x = finiteObsSignature π_vec x'`. -/
theorem obsEquiv_range_iff_finiteObsSignature_eq {m : ℕ}
    (π_vec : Fin m → ObserverChannel.{u, v} X) (x x' : X) :
    ObsEquiv (Set.range π_vec) x x' ↔
      finiteObsSignature π_vec x = finiteObsSignature π_vec x' := by
  simp only [obsEquiv_iff, Set.forall_mem_range, funext_iff, finiteObsSignature_apply]

end FiniteSignatures

section InitialPartition

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- Initial observer partition `P₀` induced by grouping states with equal signatures `σ x`. -/
noncomputable def initialObsPartition {α : Type*} (σ : X → α) :
    Finpartition (Finset.univ : Finset X) :=
  let _ : DecidableEq α := Classical.typeDecidableEq α
  Finpartition.ker σ

/-- Definitional unfolding of `initialObsPartition`. -/
theorem initialObsPartition_def {α : Type*} (σ : X → α) :
    initialObsPartition σ =
      (let _ : DecidableEq α := Classical.typeDecidableEq α
       Finpartition.ker σ) := by rfl

/-- Membership in `(initialObsPartition σ).part x` holds if and only if `σ x = σ x'`. -/
@[simp, grind =]
theorem mem_part_initialObsPartition_iff {α : Type*} {σ : X → α} {x x' : X} :
    x' ∈ (initialObsPartition σ).part x ↔ σ x = σ x' := by
  let _ : DecidableEq α := Classical.typeDecidableEq α
  exact Finpartition.mem_part_ker_iff (s := σ)

/-- `P` refines `initialObsPartition σ` if and only if `σ` is constant on every block of `P`. -/
theorem le_initialObsPartition_iff {α : Type*}
    {P : Finpartition (Finset.univ : Finset X)} {σ : X → α} :
    P ≤ initialObsPartition σ ↔ ∀ B ∈ P.parts, ∀ x ∈ B, ∀ x' ∈ B, σ x = σ x' := by
  let _ : DecidableEq α := Classical.typeDecidableEq α
  exact Finpartition.le_ker_iff (P := P) (s := σ)

/-- When `α` has decidable equality, `initialObsPartition σ` equals `Finpartition.ker σ`. -/
theorem initialObsPartition_eq_ker {α : Type*} [DecidableEq α] (σ : X → α) :
    initialObsPartition σ = Finpartition.ker σ := by
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  ext x'; rw [mem_part_initialObsPartition_iff, Finpartition.mem_part_ker_iff]

end InitialPartition

section FiniteRefinement

variable {X : Type u} [MeasurableSpace X] [Fintype X] [DecidableEq X]

/-- Grouping states by `finiteObsSignature π_vec` computes the exact observer quotient partition
`obsQuotientPartition (Set.range π_vec)`. -/
theorem initialObsPartition_finiteObsSignature {m : ℕ}
    (π_vec : Fin m → ObserverChannel.{u, v} X) :
    initialObsPartition (finiteObsSignature π_vec) =
      obsQuotientPartition (Set.range π_vec) := by
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  ext x'
  rw [mem_part_initialObsPartition_iff, mem_part_obsQuotientPartition_iff,
    obsEquiv_range_iff_finiteObsSignature_eq]

/-- Partition compatibility of a transition kernel `K` with respect to `P`: states in the same
block of `P` induce identical pushforward distributions on `Quotient (Setoid.ker P.part)`. -/
def IsPartitionCompatible (K : Kernel X X)
    (P : Finpartition (Finset.univ : Finset X)) : Prop :=
  ∀ x x' : X, P.part x = P.part x' →
    (K x).map (Quotient.mk (Setoid.ker P.part)) = (K x').map (Quotient.mk (Setoid.ker P.part))

/-- Definitional unfolding of `IsPartitionCompatible`. -/
theorem isPartitionCompatible_def (K : Kernel X X)
    (P : Finpartition (Finset.univ : Finset X)) :
    IsPartitionCompatible K P =
      (∀ x x' : X, P.part x = P.part x' →
        (K x).map (Quotient.mk (Setoid.ker P.part)) =
          (K x').map (Quotient.mk (Setoid.ker P.part))) := by rfl

/-- Characterization of `IsPartitionCompatible`. -/
@[simp, grind =]
theorem isPartitionCompatible_iff {K : Kernel X X}
    {P : Finpartition (Finset.univ : Finset X)} :
    IsPartitionCompatible K P ↔
      ∀ x x' : X, P.part x = P.part x' →
        (K x).map (Quotient.mk (Setoid.ker P.part)) =
          (K x').map (Quotient.mk (Setoid.ker P.part)) := by rfl

/-- Compatibility of `K` with `obsQuotientPartition Pi` coincides with
`IsQuotientCompatible Pi K`. -/
theorem isPartitionCompatible_obsQuotientPartition_iff
    (Pi : Set (ObserverChannel.{u, v} X)) (K : Kernel X X) :
    IsPartitionCompatible K (obsQuotientPartition Pi) ↔ IsQuotientCompatible Pi K := by
  let P := obsQuotientPartition Pi
  let qP : X → Quotient (Setoid.ker P.part) := Quotient.mk (Setoid.ker P.part)
  have hmqP : Measurable qP := @measurable_quotient_mk' X _ (Setoid.ker P.part)
  have hrel : ∀ x x' : X, P.part x = P.part x' ↔ ObsEquiv Pi x x' :=
    fun _ _ ↦ part_obsQuotientPartition_eq_iff
  rw [isPartitionCompatible_iff, isQuotientCompatible_iff_forall_measurableSet]
  constructor
  · intro h x x' B hxx' hB
    let f : Quotient (Setoid.ker P.part) → ObsQuotient X Pi :=
      Quotient.lift (quotientMap Pi) fun a b hab ↦
        (quotientMap_eq_iff Pi a b).mpr ((hrel a b).mp hab)
    have hf : Measurable f :=
      (measurable_from_quotient (s := Setoid.ker P.part)).2 (measurable_quotientMap Pi)
    have hm := congrArg (fun μ ↦ μ (f ⁻¹' B)) (h x x' ((hrel x x').mpr hxx'))
    rw [Measure.map_apply hmqP (hf hB), Measure.map_apply hmqP (hf hB)] at hm
    exact hm
  · intro h x x' hxx'
    ext E hE
    rw [Measure.map_apply hmqP hE, Measure.map_apply hmqP hE]
    let g : ObsQuotient X Pi → Quotient (Setoid.ker P.part) :=
      Quotient.lift qP fun a b hab ↦
        @Quotient.sound X (Setoid.ker P.part) a b ((hrel a b).mpr hab)
    have hg : Measurable g := (measurable_from_quotient (s := obsSetoid Pi)).2 hmqP
    exact h x x' (g ⁻¹' E) ((hrel x x').mp hxx') (hg hE)

/-- Block transition vector `β_K(P, x) : P.parts → ℝ≥0∞` sending each block `b ∈ P.parts` to the
transition probability `K x b` of landing in `b` from state `x`. -/
noncomputable def blockTransitionVec (K : Kernel X X)
    (P : Finpartition (Finset.univ : Finset X)) (x : X) (b : P.parts) : ℝ≥0∞ :=
  K x (b.1 : Set X)

/-- Definitional unfolding of `blockTransitionVec`. -/
theorem blockTransitionVec_def (K : Kernel X X)
    (P : Finpartition (Finset.univ : Finset X)) :
    blockTransitionVec K P = fun x (b : P.parts) ↦ K x (b.1 : Set X) := by rfl

/-- Pointwise evaluation of `blockTransitionVec`. -/
@[simp, grind =]
theorem blockTransitionVec_apply (K : Kernel X X)
    (P : Finpartition (Finset.univ : Finset X)) (x : X) (b : P.parts) :
    blockTransitionVec K P x b = K x (b.1 : Set X) := by rfl

/-- When singletons in `X` are measurable, `blockTransitionVec K P x b = ∑ y ∈ b.1, K x {y}`. -/
theorem blockTransitionVec_eq_sum_singleton [MeasurableSingletonClass X]
    (K : Kernel X X) (P : Finpartition (Finset.univ : Finset X)) (x : X) (b : P.parts) :
    blockTransitionVec K P x b = ∑ y ∈ b.1, K x {y} := by
  have hbu : (b.1 : Set X) = ⋃ y ∈ b.1, ({y} : Set X) := by ext; simp
  rw [blockTransitionVec_apply, hbu,
    measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun y _ ↦ measurableSet_singleton y)]

/-- **Finite compatibility test**: on a finite state space with measurable singletons, a kernel
`K` is compatible with a partition `P` if and only if states in each block of `P` have equal
block transition vectors `blockTransitionVec K P`. -/
theorem finite_compatibility_test [MeasurableSingletonClass X]
    (K : Kernel X X) (P : Finpartition (Finset.univ : Finset X)) :
    IsPartitionCompatible K P ↔
      ∀ x x' : X, P.part x = P.part x' →
        blockTransitionVec K P x = blockTransitionVec K P x' := by
  let qP : X → Quotient (Setoid.ker P.part) := Quotient.mk (Setoid.ker P.part)
  have hmqP : Measurable qP := @measurable_quotient_mk' X _ (Setoid.ker P.part)
  have hqeq : ∀ a b : X, qP a = qP b ↔ P.part a = P.part b :=
    fun a b ↦ @Quotient.eq X (Setoid.ker P.part) a b
  rw [isPartitionCompatible_iff]
  constructor
  · intro h x x' hxx'
    funext ⟨b, hb⟩
    rw [blockTransitionVec_apply, blockTransitionVec_apply]
    let q₀ := qP (P.partRep hb)
    have hpre : qP ⁻¹' ({q₀} : Set (Quotient (Setoid.ker P.part))) = (b : Set X) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, q₀, hqeq, P.part_partRep hb,
        mem_coe, P.part_eq_iff_mem hb]
    have hmeas : MeasurableSet ({q₀} : Set (Quotient (Setoid.ker P.part))) := by
      change MeasurableSet (qP ⁻¹' {q₀}); exact hpre ▸ b.measurableSet
    have happ := congrArg (fun μ ↦ μ {q₀}) (h x x' hxx')
    rw [Measure.map_apply hmqP hmeas, Measure.map_apply hmqP hmeas, hpre] at happ
    exact happ
  · intro h x x' hxx'
    have hvec := congrFun (h x x' hxx')
    ext E hE
    rw [Measure.map_apply hmqP hE, Measure.map_apply hmqP hE]
    classical
    let F : Finset (Finset X) :=
      P.parts.filter fun b ↦ ∃ hb : b ∈ P.parts, qP (P.partRep hb) ∈ E
    have hpre : qP ⁻¹' E = ⋃ b ∈ F, (b : Set X) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, mem_coe, F, Finset.mem_filter]
      refine ⟨fun hy ↦ ?_, fun ⟨b, ⟨_, hb, hrep⟩, hyb⟩ ↦ ?_⟩
      · have hby : P.part y ∈ P.parts := P.part_mem.2 (mem_univ y)
        exact ⟨P.part y, ⟨hby, hby, ((hqeq _ _).mpr (P.part_partRep hby)).symm ▸ hy⟩,
          P.mem_part (mem_univ y)⟩
      · rwa [(hqeq _ _).mpr ((P.part_eq_of_mem hb hyb).trans (P.part_partRep hb).symm)]
    have hdisj : (F : Set (Finset X)).PairwiseDisjoint (fun b : Finset X ↦ (b : Set X)) :=
      fun _ hb₁ _ hb₂ hne ↦ Finset.disjoint_coe.mpr
        (P.disjoint (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 hne)
    rw [hpre, measure_biUnion_finset hdisj (fun b _ ↦ b.measurableSet),
      measure_biUnion_finset hdisj (fun b _ ↦ b.measurableSet)]
    exact Finset.sum_congr rfl fun b hb ↦ hvec ⟨b, (Finset.mem_filter.mp hb).1⟩

/-- Kernel-partition form of `finite_compatibility_test`: `K` is `P`-compatible if and only if
`P` refines `initialObsPartition (blockTransitionVec K P)`. -/
theorem isPartitionCompatible_iff_le_ker_blockTransitionVec [MeasurableSingletonClass X]
    (K : Kernel X X) (P : Finpartition (Finset.univ : Finset X)) :
    IsPartitionCompatible K P ↔ P ≤ initialObsPartition (blockTransitionVec K P) := by
  rw [finite_compatibility_test, le_initialObsPartition_iff]
  exact ⟨fun h B hB x hx x' hx' ↦
      h x x' ((P.part_eq_of_mem hB hx).trans (P.part_eq_of_mem hB hx').symm),
    fun h x x' hxx' ↦ h (P.part x) (P.part_mem.2 (mem_univ x)) x (P.mem_part (mem_univ x))
      x' (hxx' ▸ P.mem_part (mem_univ x'))⟩

/-- One-step partition refinement operator: refines each block of `P` by grouping states with
equal pairs `(σ x, blockTransitionVec K P x)`. -/
noncomputable def refinePartitionStep {α : Type*}
    (K : Kernel X X) (σ : X → α) (P : Finpartition (Finset.univ : Finset X)) :
    Finpartition (Finset.univ : Finset X) :=
  P ⊓ initialObsPartition (fun x ↦ (σ x, blockTransitionVec K P x))

/-- Definitional unfolding of `refinePartitionStep`. -/
theorem refinePartitionStep_def {α : Type*}
    (K : Kernel X X) (σ : X → α) (P : Finpartition (Finset.univ : Finset X)) :
    refinePartitionStep K σ P =
      P ⊓ initialObsPartition (fun x ↦ (σ x, blockTransitionVec K P x)) := by rfl

/-- Block membership characterization for `refinePartitionStep`. -/
@[simp, grind =]
theorem mem_part_refinePartitionStep_iff {α : Type*}
    {K : Kernel X X} {σ : X → α} {P : Finpartition (Finset.univ : Finset X)} {x x' : X} :
    x' ∈ (refinePartitionStep K σ P).part x ↔
      x' ∈ P.part x ∧ σ x = σ x' ∧ blockTransitionVec K P x = blockTransitionVec K P x' := by
  rw [refinePartitionStep_def, Finpartition.part_inf, Finset.mem_inter,
    mem_part_initialObsPartition_iff, Prod.mk.injEq]

/-- `refinePartitionStep K σ P` always refines `P`. -/
theorem refinePartitionStep_le {α : Type*}
    (K : Kernel X X) (σ : X → α) (P : Finpartition (Finset.univ : Finset X)) :
    refinePartitionStep K σ P ≤ P := inf_le_left

/-- Strict refinement at `refinePartitionStep` strictly increases the number of blocks. -/
theorem card_parts_lt_of_refinePartitionStep_lt {α : Type*}
    {K : Kernel X X} {σ : X → α} {P : Finpartition (Finset.univ : Finset X)}
    (hlt : refinePartitionStep K σ P < P) :
    #P.parts < #(refinePartitionStep K σ P).parts :=
  Finpartition.card_parts_lt_of_lt hlt

/-- Any non-fixed step `refinePartitionStep K σ P ≠ P` strictly increases the number of blocks. -/
theorem card_parts_lt_of_refinePartitionStep_ne {α : Type*}
    {K : Kernel X X} {σ : X → α} {P : Finpartition (Finset.univ : Finset X)}
    (hne : refinePartitionStep K σ P ≠ P) :
    #P.parts < #(refinePartitionStep K σ P).parts :=
  Finpartition.card_parts_lt_of_lt (lt_of_le_of_ne (refinePartitionStep_le K σ P) hne)

/-- Fixed-point characterization for `refinePartitionStep`: `P` is fixed if and only if `P`
refines `initialObsPartition σ` and `K` is `P`-compatible. -/
theorem refinePartitionStep_eq_self_iff [MeasurableSingletonClass X]
    {α : Type*} {K : Kernel X X} {σ : X → α} {P : Finpartition (Finset.univ : Finset X)} :
    refinePartitionStep K σ P = P ↔
      P ≤ initialObsPartition σ ∧ IsPartitionCompatible K P := by
  rw [refinePartitionStep_def, inf_eq_left, isPartitionCompatible_iff_le_ker_blockTransitionVec,
    le_initialObsPartition_iff, le_initialObsPartition_iff, le_initialObsPartition_iff]
  exact ⟨fun h ↦ ⟨fun B hB x hx x' hx' ↦ (Prod.mk.inj (h B hB x hx x' hx')).1,
      fun B hB x hx x' hx' ↦ (Prod.mk.inj (h B hB x hx x' hx')).2⟩,
    fun ⟨h₁, h₂⟩ B hB x hx x' hx' ↦ Prod.ext (h₁ B hB x hx x' hx') (h₂ B hB x hx x' hx')⟩

private lemma blockTransitionVec_eq_of_le [MeasurableSingletonClass X]
    {K : Kernel X X} {Q P : Finpartition (Finset.univ : Finset X)} (hQP : Q ≤ P)
    {x x' : X} (hvec : blockTransitionVec K Q x = blockTransitionVec K Q x') :
    blockTransitionVec K P x = blockTransitionVec K P x' := by
  funext ⟨C, hC⟩
  rw [blockTransitionVec_apply, blockTransitionVec_apply]
  let F : Finset (Finset X) := Q.parts.filter (· ⊆ C)
  have hbi : F.biUnion id = C := Finpartition.biUnion_filter_subset_eq_of_le hQP hC
  have hset : (C : Set X) = ⋃ D ∈ F, (D : Set X) := by rw [← hbi, Finset.coe_biUnion]; rfl
  have hdisj : (F : Set (Finset X)).PairwiseDisjoint (fun D : Finset X ↦ (D : Set X)) :=
    fun _ hD₁ _ hD₂ hne ↦ Finset.disjoint_coe.mpr
      (Q.disjoint (Finset.mem_filter.mp hD₁).1 (Finset.mem_filter.mp hD₂).1 hne)
  rw [hset, measure_biUnion_finset hdisj (fun D _ ↦ D.measurableSet),
    measure_biUnion_finset hdisj (fun D _ ↦ D.measurableSet)]
  exact Finset.sum_congr rfl fun D hD ↦ congrFun hvec ⟨D, (Finset.mem_filter.mp hD).1⟩

/-- Monotonicity of `refinePartitionStep` in the refinement order `≤`. -/
theorem refinePartitionStep_mono [MeasurableSingletonClass X]
    {α : Type*} (K : Kernel X X) (σ : X → α) : Monotone (refinePartitionStep K σ) := by
  intro Q P hQP
  rw [refinePartitionStep_def, refinePartitionStep_def]
  refine le_inf (inf_le_left.trans hQP) (le_initialObsPartition_iff.mpr fun B hB x hx x' hx' ↦ ?_)
  have hmem :
      x' ∈ (Q ⊓ initialObsPartition (fun z ↦ (σ z, blockTransitionVec K Q z))).part x := by
    rw [(Q ⊓ _).part_eq_of_mem hB hx]; exact hx'
  rw [Finpartition.part_inf, Finset.mem_inter, mem_part_initialObsPartition_iff,
    Prod.mk.injEq] at hmem
  exact Prod.ext hmem.2.1 (blockTransitionVec_eq_of_le hQP hmem.2.2)

/-- Iterative partition-refinement sequence `P_i` starting from `P₀ = initialObsPartition σ`. -/
noncomputable def refinePartitionIter {α : Type*}
    (K : Kernel X X) (σ : X → α) : ℕ → Finpartition (Finset.univ : Finset X)
  | 0 => initialObsPartition σ
  | i + 1 => refinePartitionStep K σ (refinePartitionIter K σ i)

/-- Definitional unfolding of `refinePartitionIter` as function iteration of
`refinePartitionStep K σ` from `initialObsPartition σ`. -/
theorem refinePartitionIter_def {α : Type*} (K : Kernel X X) (σ : X → α) :
    refinePartitionIter K σ =
      fun i ↦ (refinePartitionStep K σ)^[i] (initialObsPartition σ) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [refinePartitionIter, ih, Function.iterate_succ_apply']

/-- Base-case evaluation of `refinePartitionIter` at `0`. -/
@[simp, grind =]
theorem refinePartitionIter_zero {α : Type*} (K : Kernel X X) (σ : X → α) :
    refinePartitionIter K σ 0 = initialObsPartition σ := by rfl

/-- Step-case evaluation of `refinePartitionIter` at `i + 1`. -/
@[simp, grind =]
theorem refinePartitionIter_succ {α : Type*} (K : Kernel X X) (σ : X → α) (i : ℕ) :
    refinePartitionIter K σ (i + 1) = refinePartitionStep K σ (refinePartitionIter K σ i) := by
  rfl

/-- Each iterate `refinePartitionIter K σ (i + 1)` refines `refinePartitionIter K σ i`. -/
theorem refinePartitionIter_succ_le {α : Type*} (K : Kernel X X) (σ : X → α) (i : ℕ) :
    refinePartitionIter K σ (i + 1) ≤ refinePartitionIter K σ i := refinePartitionStep_le K σ _

/-- `refinePartitionIter K σ` is antitone (progressively refines partitions). -/
theorem refinePartitionIter_antitone {α : Type*} (K : Kernel X X) (σ : X → α) :
    Antitone (refinePartitionIter K σ) :=
  antitone_nat_of_succ_le (refinePartitionIter_succ_le K σ)

/-- Along the refinement trajectory starting from `initialObsPartition σ`, each step agrees with
the direct kernel partition `initialObsPartition (fun x ↦ (σ x, blockTransitionVec K P_i x))`. -/
theorem refinePartitionIter_succ_eq_initialObsPartition [MeasurableSingletonClass X]
    {α : Type*} (K : Kernel X X) (σ : X → α) :
    ∀ i : ℕ, refinePartitionIter K σ (i + 1) =
      initialObsPartition (fun x ↦ (σ x, blockTransitionVec K (refinePartitionIter K σ i) x))
  | 0 => by
    refine Finpartition.ext_of_part fun x _ ↦ ?_
    ext x'
    rw [refinePartitionIter_succ, mem_part_refinePartitionStep_iff, refinePartitionIter_zero,
      mem_part_initialObsPartition_iff, mem_part_initialObsPartition_iff, Prod.mk.injEq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  | i + 1 => by
    have ih := refinePartitionIter_succ_eq_initialObsPartition K σ i
    have hle := refinePartitionIter_succ_le K σ i
    refine Finpartition.ext_of_part fun x _ ↦ ?_
    ext x'
    rw [refinePartitionIter_succ, mem_part_refinePartitionStep_iff,
      mem_part_initialObsPartition_iff, Prod.mk.injEq]
    refine ⟨fun h ↦ h.2, fun ⟨hσ, hβ⟩ ↦ ⟨?_, hσ, hβ⟩⟩
    rw [ih, mem_part_initialObsPartition_iff, Prod.mk.injEq]
    exact ⟨hσ, blockTransitionVec_eq_of_le hle hβ⟩

/-- Strict refinement at step `i` occurs if and only if the block finset `.parts` changes. -/
theorem refinePartitionIter_parts_ne_iff_lt {α : Type*}
    (K : Kernel X X) (σ : X → α) (i : ℕ) :
    (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts ↔
      refinePartitionIter K σ (i + 1) < refinePartitionIter K σ i := by
  rw [ne_eq, ← Finpartition.ext_iff]
  exact ⟨lt_of_le_of_ne (refinePartitionIter_succ_le K σ i), ne_of_lt⟩

private lemma card_parts_add_strict_refinements_le {α : Type*}
    (K : Kernel X X) (σ : X → α) :
    ∀ m : ℕ,
      #(refinePartitionIter K σ 0).parts +
        #{i ∈ Finset.range m |
          (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts} ≤
          #(refinePartitionIter K σ m).parts
  | 0 => by simp
  | m + 1 => by
    have ih := card_parts_add_strict_refinements_le K σ m
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hne
    · have hcard := Finpartition.card_parts_lt_of_lt
        ((refinePartitionIter_parts_ne_iff_lt K σ m).mp hne)
      rw [Finset.card_insert_of_notMem (by simp)]; omega
    · rw [show refinePartitionIter K σ (m + 1) = refinePartitionIter K σ m from
        Finpartition.ext (Decidable.of_not_not hne)]
      exact ih

/-- At most `Fintype.card X - 1` strict refinements can occur over any number of iterations. -/
theorem card_strict_refinements_le_card_sub_one {α : Type*}
    (K : Kernel X X) (σ : X → α) (m : ℕ) :
    #{i ∈ Finset.range m |
        (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts} ≤
      Fintype.card X - 1 := by
  have hsum := card_parts_add_strict_refinements_le K σ m
  have htop : #(refinePartitionIter K σ m).parts ≤ Fintype.card X := by
    simpa only [Finset.card_univ] using (refinePartitionIter K σ m).card_parts_le_card
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · omega
  · have huniv : (Finset.univ : Finset X).Nonempty :=
      Finset.card_pos.mp (by simpa only [Finset.card_univ] using hpos)
    have hbot : 1 ≤ #(refinePartitionIter K σ 0).parts :=
      Finset.card_pos.mpr ((refinePartitionIter K σ 0).parts_nonempty huniv.ne_empty)
    omega

private lemma refinePartitionIter_eq_of_fixed {α : Type*}
    {K : Kernel X X} {σ : X → α} {i : ℕ}
    (hfix : refinePartitionStep K σ (refinePartitionIter K σ i) = refinePartitionIter K σ i) :
    ∀ j : ℕ, i ≤ j → refinePartitionIter K σ j = refinePartitionIter K σ i := by
  intro j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, refinePartitionIter_succ, ih (Nat.le_add_right i d), hfix]

/-- `refinePartitionIter K σ` reaches a fixed point after at most `Fintype.card X - 1` steps. -/
theorem refinePartitionIter_fixed_at_card_sub_one {α : Type*}
    (K : Kernel X X) (σ : X → α) :
    refinePartitionStep K σ (refinePartitionIter K σ (Fintype.card X - 1)) =
      refinePartitionIter K σ (Fintype.card X - 1) := by
  by_contra hne
  have hne_all : ∀ i ∈ Finset.range (Fintype.card X),
      (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts := by
    intro i hi hparts
    apply hne
    have heq : refinePartitionStep K σ (refinePartitionIter K σ i) =
        refinePartitionIter K σ i := Finpartition.ext hparts
    have hi_le : i ≤ Fintype.card X - 1 := by rw [Finset.mem_range] at hi; omega
    rw [← refinePartitionIter_succ,
      refinePartitionIter_eq_of_fixed heq _ (hi_le.trans (Nat.le_succ _)),
      refinePartitionIter_eq_of_fixed heq _ hi_le]
  have hcard_eq :
      #{i ∈ Finset.range (Fintype.card X) |
        (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts} =
        Fintype.card X := by rw [Finset.filter_true_of_mem hne_all, Finset.card_range]
  have hbound := card_strict_refinements_le_card_sub_one K σ (Fintype.card X)
  have hpos : 0 < Fintype.card X := by
    by_contra h0
    have hz : Fintype.card X = 0 := by omega
    have hz1 : Fintype.card X - 1 = 0 := by omega
    rw [hz1] at hne
    have htop : #(refinePartitionStep K σ (refinePartitionIter K σ 0)).parts ≤ 0 := by
      simpa only [Finset.card_univ, hz] using
        (refinePartitionStep K σ (refinePartitionIter K σ 0)).card_parts_le_card
    have hinc := card_parts_lt_of_refinePartitionStep_ne hne
    omega
  omega

/-- Stable observer quotient partition `P⋆` returned by the finite refinement algorithm. -/
noncomputable def stableObsPartition {α : Type*}
    (K : Kernel X X) (σ : X → α) : Finpartition (Finset.univ : Finset X) :=
  refinePartitionIter K σ (Fintype.card X - 1)

/-- Definitional unfolding of `stableObsPartition`. -/
theorem stableObsPartition_def {α : Type*} (K : Kernel X X) (σ : X → α) :
    stableObsPartition K σ = refinePartitionIter K σ (Fintype.card X - 1) := by rfl

/-- `stableObsPartition K σ` is a fixed point of `refinePartitionStep K σ`. -/
@[simp, grind =]
theorem refinePartitionStep_stableObsPartition {α : Type*} (K : Kernel X X) (σ : X → α) :
    refinePartitionStep K σ (stableObsPartition K σ) = stableObsPartition K σ :=
  refinePartitionIter_fixed_at_card_sub_one K σ

/-- **Correctness of stable quotient refinement**: on a finite state space `X`, the iterative
partition refinement algorithm terminates after at most `Fintype.card X - 1` strict refinements,
and the returned partition `stableObsPartition K σ` refines `initialObsPartition σ`, is
`K`-compatible, and is the coarsest (`greatest` in `≤`) `K`-compatible refinement of
`initialObsPartition σ`. -/
theorem correctness_stable_quotient_refinement [MeasurableSingletonClass X]
    {α : Type*} (K : Kernel X X) (σ : X → α) :
    (∀ m : ℕ,
      #{i ∈ Finset.range m |
          (refinePartitionIter K σ (i + 1)).parts ≠ (refinePartitionIter K σ i).parts} ≤
        Fintype.card X - 1) ∧
      stableObsPartition K σ ≤ initialObsPartition σ ∧
      IsPartitionCompatible K (stableObsPartition K σ) ∧
      ∀ Q : Finpartition (Finset.univ : Finset X),
        Q ≤ initialObsPartition σ → IsPartitionCompatible K Q →
          Q ≤ stableObsPartition K σ := by
  have hfix := (refinePartitionStep_eq_self_iff (K := K) (σ := σ)
    (P := stableObsPartition K σ)).mp (refinePartitionStep_stableObsPartition K σ)
  refine ⟨card_strict_refinements_le_card_sub_one K σ, hfix.1, hfix.2, fun Q hQ₀ hQK ↦ ?_⟩
  have hQfix : refinePartitionStep K σ Q = Q := refinePartitionStep_eq_self_iff.mpr ⟨hQ₀, hQK⟩
  have hind : ∀ i : ℕ, Q ≤ refinePartitionIter K σ i := fun i ↦ by
    induction i with
    | zero => exact hQ₀
    | succ i ih => rw [refinePartitionIter_succ, ← hQfix]; exact refinePartitionStep_mono K σ ih
  exact hind (Fintype.card X - 1)

/-- Specialization of `correctness_stable_quotient_refinement` to `finiteObsSignature π_vec`:
`stableObsPartition K (finiteObsSignature π_vec)` is the coarsest `K`-compatible refinement of
`obsQuotientPartition (Set.range π_vec)`. -/
theorem correctness_stable_quotient_refinement_obsSignature [MeasurableSingletonClass X]
    {m : ℕ} (K : Kernel X X) (π_vec : Fin m → ObserverChannel.{u, v} X) :
    stableObsPartition K (finiteObsSignature π_vec) ≤
        obsQuotientPartition (Set.range π_vec) ∧
      IsPartitionCompatible K (stableObsPartition K (finiteObsSignature π_vec)) ∧
      ∀ Q : Finpartition (Finset.univ : Finset X),
        Q ≤ obsQuotientPartition (Set.range π_vec) → IsPartitionCompatible K Q →
          Q ≤ stableObsPartition K (finiteObsSignature π_vec) := by
  have hmain := correctness_stable_quotient_refinement K (finiteObsSignature π_vec)
  rw [initialObsPartition_finiteObsSignature π_vec] at hmain
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end FiniteRefinement

end Papers.arxiv_2607_03610
