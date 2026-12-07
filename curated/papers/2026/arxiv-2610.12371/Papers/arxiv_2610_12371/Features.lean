module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity
public import Papers.arxiv_2610_12371.StarCorrection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

/-!
# Preservation of Topological and Geometric Features

Formalizes feature-specific bound constructions, nondegenerate star classifiers, and preservation
guarantees for critical points, piecewise-linear Morse–Smale segmentations, local orderings,
isocontours, sublevel and superlevel sets, empirical quantiles, and simultaneous multi-feature
combinations from Sections 3.2, 4.3, and Appendix A.3 of Gorski, Liang, Guo, and Wang
(`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.IsOrdinaryVertex`, `Papers.arxiv_2610_12371.IsCriticalVertex`,
  `Papers.arxiv_2610_12371.IsDegenerateCriticalVertex`,
  `Papers.arxiv_2610_12371.CriticalityType`, `Papers.arxiv_2610_12371.criticalityTypeOf`,
  `Papers.arxiv_2610_12371.plMorseIndex3D`,
  `Papers.arxiv_2610_12371.criticalitySignature`,
  `Papers.arxiv_2610_12371.criticalPointClassifier`,
  `Papers.arxiv_2610_12371.criticalPoints_preserved_featureZ`: PL critical-point classification
  and unconditional tie-safe preservation without local injectivity hypotheses.
- `Papers.arxiv_2610_12371.forwardStep`, `Papers.arxiv_2610_12371.backwardStep`,
  `Papers.arxiv_2610_12371.forwardIntegralLine`,
  `Papers.arxiv_2610_12371.backwardIntegralLine`,
  `Papers.arxiv_2610_12371.forwardTerminal`, `Papers.arxiv_2610_12371.backwardTerminal`,
  `Papers.arxiv_2610_12371.SameMorseSmaleCell`,
  `Papers.arxiv_2610_12371.morseSmaleClassifier`,
  `Papers.arxiv_2610_12371.morseSmaleSegmentation_preserved_featureZ`: steepest-ascent/descent
  integral lines, terminal extrema, Morse–Smale cells, and segmentation preservation.
- `Papers.arxiv_2610_12371.localOrderClassifier`,
  `Papers.arxiv_2610_12371.localOrder_preserved_featureZ`: star link-partition preservation for
  local order and boundary-safe dual link bitmasks.
- `Papers.arxiv_2610_12371.isocontourLowerBound`,
  `Papers.arxiv_2610_12371.isocontourUpperBound`,
  `Papers.arxiv_2610_12371.simplexIntersectsIsocontour`,
  `Papers.arxiv_2610_12371.isocontours_preserved_of_isInBounds`,
  `Papers.arxiv_2610_12371.isocontours_sublevel_superlevel_preserved_featureZ`: isocontour,
  sublevel set, and superlevel set preservation.
- `Papers.arxiv_2610_12371.quantileLowerBound`,
  `Papers.arxiv_2610_12371.quantileUpperBound`,
  `Papers.arxiv_2610_12371.quantiles_preserved_of_isInBounds`,
  `Papers.arxiv_2610_12371.quantiles_preserved_featureZ`,
  `Papers.arxiv_2610_12371.finLowerBound`, `Papers.arxiv_2610_12371.finUpperBound`,
  `Papers.arxiv_2610_12371.combinedFeatures_preserved_featureZ`: empirical quantile and
  simultaneous multi-feature preservation.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section BitmaskAndSubcomplexHelpers

private lemma sum_fin_pow_two_inj {n : ℕ} {A B : Finset (Fin n)}
    (h : ∑ i ∈ A, 2 ^ (i : ℕ) = ∑ i ∈ B, 2 ^ (i : ℕ)) : A = B := by
  induction n with
  | zero => exact Subsingleton.elim A B
  | succ n ih =>
    have sum_eq : ∀ S : Finset (Fin (n + 1)), ∑ i ∈ S, 2 ^ (i : ℕ) =
        (if (0 : Fin (n + 1)) ∈ S then 1 else 0) +
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ S), 2 ^ (j : ℕ) := fun S ↦ by
      rw [← Finset.univ_inter S, ← Finset.sum_ite_mem Finset.univ S, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, Finset.univ_inter,
        Finset.mul_sum, Finset.sum_filter]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.succ ∈ S <;> simp [hj, mul_comm])
    have hpar : ∀ (p q : Prop) [Decidable p] [Decidable q] (sa sb : ℕ),
        (if p then 1 else 0) + 2 * sa = (if q then 1 else 0) + 2 * sb → (p ↔ q) ∧ sa = sb :=
      fun p q _ _ sa sb hab ↦ by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at hab ⊢ <;> omega
    rw [sum_eq A, sum_eq B] at h; obtain ⟨h0, hs⟩ := hpar _ _ _ _ h
    have hsucc := Finset.ext_iff.mp (ih hs)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsucc
    ext i; induction i using Fin.inductionOn with | zero => exact h0 | succ j _ => exact hsucc j

/-- Canonical integer bitmask encoding predicate `P` over `S` via `Fintype.equivFin V`. -/
noncomputable def starBitmask {V : Type*} [Fintype V]
    (S : Finset V) (P : V → Prop) : ℤ := by
  classical exact ∑ y ∈ S, if P y then (2 : ℤ) ^ (Fintype.equivFin V y : ℕ) else 0

/-- Two star bitmasks on `S` agree iff their defining predicates agree on every vertex in `S`. -/
theorem starBitmask_eq_iff {V : Type*} [Fintype V] (S : Finset V) (P Q : V → Prop) :
    starBitmask S P = starBitmask S Q ↔ ∀ y ∈ S, (P y ↔ Q y) := by
  classical
  let e := Fintype.equivFin V
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.sum_congr rfl fun y hy ↦ by
    by_cases hPy : P y <;> [simp [hPy, (h y hy).mp hPy]; simp [hPy, mt (h y hy).mpr hPy]]⟩
  have hnat : (∑ y ∈ S, if P y then 2 ^ (e y : ℕ) else 0) =
      (∑ y ∈ S, if Q y then 2 ^ (e y : ℕ) else 0) :=
    Int.ofNat.inj (by simpa [starBitmask, e] using h)
  let A := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ e.symm i ∈ S ∧ P (e.symm i)
  let B := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ e.symm i ∈ S ∧ Q (e.symm i)
  have hsum : ∀ (R : V → Prop) (T : Finset (Fin (Fintype.card V))),
      (∀ i, i ∈ T ↔ e.symm i ∈ S ∧ R (e.symm i)) →
      (∑ y ∈ S, if R y then 2 ^ (e y : ℕ) else 0) = ∑ i ∈ T, 2 ^ (i : ℕ) := fun R T hT ↦ by
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem Finset.univ S]
    have h1 : (∑ x ∈ Finset.univ, if x ∈ S then if R x then 2 ^ (e x : ℕ) else 0 else 0) =
        ∑ x ∈ Finset.univ, if x ∈ S ∧ R x then 2 ^ (e x : ℕ) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        by_cases hxS : x ∈ S <;> by_cases hRx : R x <;> simp [hxS, hRx]
    rw [h1, Fintype.sum_equiv e _ (fun i ↦ if i ∈ T then 2 ^ (i : ℕ) else 0)
      (fun x ↦ by simp [hT]), Finset.sum_ite_mem Finset.univ T, Finset.univ_inter]
  rw [hsum P A (fun _ ↦ by simp [A]), hsum Q B (fun _ ↦ by simp [B])] at hnat
  intro y hy; simpa [A, B, hy] using Finset.ext_iff.mp (sum_fin_pow_two_inj hnat) (e y)

/-- Converts `P : PreAbstractSimplicialComplex V` into an `AbstractSimplicialComplex` on its
active vertex subtype `{w : V // ({w} : Finset V) ∈ P}`. -/
def linkSubcomplex {V : Type*} [DecidableEq V] (P : PreAbstractSimplicialComplex V) :
    AbstractSimplicialComplex {w : V // ({w} : Finset V) ∈ P} where
  faces := {σ | σ.image Subtype.val ∈ P}
  isRelLowerSet_faces := by
    rintro σ hσ
    exact ⟨Finset.image_nonempty.mp (P.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτne ↦
      (P.isRelLowerSet_faces hσ).2 (Finset.image_mono _ hτσ) (hτne.image _)⟩
  singleton_mem v := by simpa using v.2

/-- Membership in `linkSubcomplex P`. -/
@[simp, grind =] theorem mem_linkSubcomplex_iff {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) (σ : Finset {w : V // ({w} : Finset V) ∈ P}) :
    σ ∈ linkSubcomplex P ↔ σ.image Subtype.val ∈ P := Iff.rfl

/-- The geometric realization of `linkSubcomplex P` is canonically homeomorphic to
`P.Realization`. -/
noncomputable def realization_linkSubcomplex_homeomorph {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) : Realization (linkSubcomplex P) ≃ₜ P.Realization := by
  classical
  let j : {w : V // ({w} : Finset V) ∈ P} ↪ V := Function.Embedding.subtype _
  have hmap : (linkSubcomplex P).toPreAbstractSimplicialComplex.map j = P := by
    refine SetLike.ext fun τ ↦ ?_; rw [PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨fun ⟨_, hσ, heq⟩ ↦ heq ▸ hσ, fun hτ ↦ ?_⟩
    have hsub : (τ.subtype (fun w ↦ ({w} : Finset V) ∈ P)).image Subtype.val = τ := by
      ext w; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨(P.isRelLowerSet_faces hτ).2
        (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w), hw⟩⟩
    refine ⟨τ.subtype _, ?_, hsub⟩
    change τ.subtype _ ∈ linkSubcomplex P; rw [mem_linkSubcomplex_iff, hsub]; exact hτ
  exact (linkSubcomplex P).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    j hmap rfl (PreAbstractSimplicialComplex.le_top P)

/-- `Realization (linkSubcomplex P)` is nonempty iff `P ≠ ⊥`. -/
theorem nonempty_realization_linkSubcomplex_iff {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) : Nonempty (Realization (linkSubcomplex P)) ↔ P ≠ ⊥ := by
  refine ⟨fun ⟨p⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨v, _⟩ := ((linkSubcomplex P).isRelLowerSet_faces (support_mem _ p)).1
    have hv := v.2; subst hbot; exact hv
  · have hex : ∃ σ : Finset V, σ ∈ P := by
      by_contra hnot; push Not at hnot
      exact hne (PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem hnot))
    obtain ⟨σ, hσ⟩ := hex; obtain ⟨w, hw⟩ := (P.isRelLowerSet_faces hσ).1
    exact ⟨vertex (linkSubcomplex P) ⟨w, (P.isRelLowerSet_faces hσ).2
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)⟩⟩

private lemma preLinkRealization_congr {V : Type*} [DecidableEq V]
    {P Q : PreAbstractSimplicialComplex V} (h : P = Q) :
    (Nonempty (Realization (linkSubcomplex P)) ∧
      SimplyConnectedSpace (Realization (linkSubcomplex P))) ↔
    (Nonempty (Realization (linkSubcomplex Q)) ∧
      SimplyConnectedSpace (Realization (linkSubcomplex Q))) := by subst h; rfl

private lemma card_cc_linkSubcomplex_congr {V : Type*} [DecidableEq V]
    {P Q : PreAbstractSimplicialComplex V} (h : P = Q) :
    Nat.card (ConnectedComponents (Realization (linkSubcomplex P))) =
      Nat.card (ConnectedComponents (Realization (linkSubcomplex Q))) := by subst h; rfl

end BitmaskAndSubcomplexHelpers

section CriticalPoints

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]

/-- A vertex `x` is *ordinary* under PL scalar field `f` if both `Lk^+(x)` and `Lk^-(x)` have
nonempty simply-connected geometric realizations. -/
def IsOrdinaryVertex (f : V → ℝ) (x : V) : Prop :=
  Nonempty (Realization (linkSubcomplex (upperLink K f x))) ∧
    SimplyConnectedSpace (Realization (linkSubcomplex (upperLink K f x))) ∧
    Nonempty (Realization (linkSubcomplex (lowerLink K f x))) ∧
    SimplyConnectedSpace (Realization (linkSubcomplex (lowerLink K f x)))

/-- Definitional equation for `IsOrdinaryVertex`. -/
theorem isOrdinaryVertex_def (f : V → ℝ) (x : V) : IsOrdinaryVertex K f x ↔ Nonempty (Realization
    (linkSubcomplex (upperLink K f x))) ∧ SimplyConnectedSpace (Realization (linkSubcomplex
    (upperLink K f x))) ∧ Nonempty (Realization (linkSubcomplex (lowerLink K f x))) ∧
    SimplyConnectedSpace (Realization (linkSubcomplex (lowerLink K f x))) := Iff.rfl

/-- Congruence of `IsOrdinaryVertex` under equality of upper and lower links. -/
theorem isOrdinaryVertex_congr {f f' : V → ℝ} {x : V}
    (hup : upperLink K f x = upperLink K f' x) (hlo : lowerLink K f x = lowerLink K f' x) :
    IsOrdinaryVertex K f x ↔ IsOrdinaryVertex K f' x := by
  have h1 := preLinkRealization_congr hup; have h2 := preLinkRealization_congr hlo
  rw [isOrdinaryVertex_def, isOrdinaryVertex_def]; tauto

/-- A vertex `x` is *critical* under PL scalar field `f` if it is not ordinary. -/
def IsCriticalVertex (f : V → ℝ) (x : V) : Prop := ¬ IsOrdinaryVertex K f x

/-- Definitional equation for `IsCriticalVertex`. -/
theorem isCriticalVertex_def (f : V → ℝ) (x : V) :
    IsCriticalVertex K f x ↔ ¬ IsOrdinaryVertex K f x := Iff.rfl

/-- A 3D critical vertex `x` is *degenerate* if `Lk^+(x)` and `Lk^-(x)` have strictly more than
three total connected components. -/
def IsDegenerateCriticalVertex (f : V → ℝ) (x : V) : Prop :=
  IsCriticalVertex K f x ∧
    3 < Nat.card (ConnectedComponents (Realization (linkSubcomplex (upperLink K f x)))) +
      Nat.card (ConnectedComponents (Realization (linkSubcomplex (lowerLink K f x))))

/-- Definitional equation for `IsDegenerateCriticalVertex`. -/
theorem isDegenerateCriticalVertex_def (f : V → ℝ) (x : V) : IsDegenerateCriticalVertex K f x ↔
    IsCriticalVertex K f x ∧ 3 < Nat.card (ConnectedComponents (Realization (linkSubcomplex
      (upperLink K f x)))) + Nat.card (ConnectedComponents (Realization (linkSubcomplex
      (lowerLink K f x)))) := Iff.rfl

/-- Topological criticality classification of a vertex in `(K, f)`. -/
inductive CriticalityType : Type
  | ordinary | localMin | localMax | saddle
  deriving DecidableEq, Repr

/-- Assigns the criticality type (`ordinary`, `localMin`, `localMax`, or `saddle`) of vertex `x`
in `(K, f)` from `upperLink K f x` and `lowerLink K f x`. -/
noncomputable def criticalityTypeOf (f : V → ℝ) (x : V) : CriticalityType := by
  classical
  exact if IsOrdinaryVertex K f x then .ordinary else if lowerLink K f x = ⊥ then .localMin
    else if upperLink K f x = ⊥ then .localMax else .saddle

/-- PL Morse index of a critical vertex in a 3D triangulation (`some 0` for local minimum,
`some 1` for 1-saddle, `some 2` for 2-saddle, `some 3` for local maximum, `none` if ordinary). -/
noncomputable def plMorseIndex3D (f : V → ℝ) (x : V) : Option ℕ := by
  classical
  exact if IsCriticalVertex K f x then
    some (if lowerLink K f x = ⊥ then 0 else if upperLink K f x = ⊥ then 3
      else if Nat.card
        (ConnectedComponents (Realization (linkSubcomplex (lowerLink K f x)))) = 2 then 1 else 2)
  else none

/-- An ordinary vertex has `plMorseIndex3D K f x = none`. -/
@[simp] theorem plMorseIndex3D_eq_none_of_isOrdinary {f : V → ℝ} {x : V}
    (h : IsOrdinaryVertex K f x) : plMorseIndex3D K f x = none := by
  classical
  dsimp only [plMorseIndex3D]
  exact ite_eq_right (not_not.mpr h)

private lemma criticalityTypeOf_cases (f : V → ℝ) (x : V) :
    (IsOrdinaryVertex K f x ∧ criticalityTypeOf K f x = .ordinary) ∨
    (lowerLink K f x = ⊥ ∧ criticalityTypeOf K f x = .localMin) ∨
    (upperLink K f x = ⊥ ∧ lowerLink K f x ≠ ⊥ ∧ criticalityTypeOf K f x = .localMax) ∨
    (IsCriticalVertex K f x ∧ lowerLink K f x ≠ ⊥ ∧ upperLink K f x ≠ ⊥ ∧
      criticalityTypeOf K f x = .saddle) := by
  classical dsimp only [criticalityTypeOf]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, rfl⟩))

/-- `criticalityTypeOf K f x = .ordinary` iff `IsOrdinaryVertex K f x`. -/
@[simp] theorem criticalityTypeOf_eq_ordinary_iff (f : V → ℝ) (x : V) :
    criticalityTypeOf K f x = .ordinary ↔ IsOrdinaryVertex K f x := by
  rcases criticalityTypeOf_cases K f x with ⟨h, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨h, _, _, heq⟩ <;>
    rw [heq]
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) fun ho ↦
      (nonempty_realization_linkSubcomplex_iff _).mp ho.2.2.1 ‹_›
  · exact iff_of_false (by decide) fun ho ↦ (nonempty_realization_linkSubcomplex_iff _).mp ho.1 ‹_›
  · exact iff_of_false (by decide) h

/-- `criticalityTypeOf K f x = .localMin` iff `lowerLink K f x = ⊥`. -/
@[simp] theorem criticalityTypeOf_eq_localMin_iff (f : V → ℝ) (x : V) :
    criticalityTypeOf K f x = .localMin ↔ lowerLink K f x = ⊥ := by
  rcases criticalityTypeOf_cases K f x with ⟨h, heq⟩ | ⟨h, heq⟩ | ⟨_, h, heq⟩ | ⟨_, h, _, heq⟩ <;>
    rw [heq]
  · exact iff_of_false (by decide) ((nonempty_realization_linkSubcomplex_iff _).mp h.2.2.1)
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h
  · exact iff_of_false (by decide) h

/-- `criticalityTypeOf K f x = .localMax` iff `upperLink K f x = ⊥` and `lowerLink K f x ≠ ⊥`. -/
@[simp] theorem criticalityTypeOf_eq_localMax_iff (f : V → ℝ) (x : V) :
    criticalityTypeOf K f x = .localMax ↔ upperLink K f x = ⊥ ∧ lowerLink K f x ≠ ⊥ := by
  rcases criticalityTypeOf_cases K f x with ⟨h, heq⟩ | ⟨h, heq⟩ | ⟨h1, h2, heq⟩ | ⟨_, _, h, heq⟩ <;>
    rw [heq]
  · exact ⟨(fun hc ↦ by cases hc),
      fun hc ↦ absurd hc.1 ((nonempty_realization_linkSubcomplex_iff _).mp h.1)⟩
  · exact ⟨(fun hc ↦ by cases hc), fun hc ↦ absurd h hc.2⟩
  · exact iff_of_true rfl ⟨h1, h2⟩
  · exact ⟨(fun hc ↦ by cases hc), fun hc ↦ absurd hc.1 h⟩

/-- `criticalityTypeOf K f x = .saddle` iff `x` is critical with `lowerLink K f x ≠ ⊥` and
`upperLink K f x ≠ ⊥`. -/
@[simp] theorem criticalityTypeOf_eq_saddle_iff (f : V → ℝ) (x : V) :
    criticalityTypeOf K f x = .saddle ↔
      IsCriticalVertex K f x ∧ lowerLink K f x ≠ ⊥ ∧ upperLink K f x ≠ ⊥ := by
  rcases criticalityTypeOf_cases K f x with
    ⟨h, heq⟩ | ⟨h, heq⟩ | ⟨h, _, heq⟩ | ⟨h1, h2, h3, heq⟩ <;> rw [heq]
  · exact ⟨(fun hc ↦ by cases hc), fun hc ↦ absurd h hc.1⟩
  · exact ⟨(fun hc ↦ by cases hc), fun hc ↦ absurd h hc.2.1⟩
  · exact ⟨(fun hc ↦ by cases hc), fun hc ↦ absurd h hc.2.2⟩
  · exact iff_of_true rfl ⟨h1, h2, h3⟩

private lemma lowerLink_eq_upperLink_neg (f : V → ℝ) (x : V) :
    lowerLink K f x = upperLink K (fun v ↦ -f v) x := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun σ ↦ ?_)
  change σ ∈ lowerLink K f x ↔ σ ∈ upperLink K (fun v ↦ -f v) x
  rw [mem_lowerLink_iff, mem_upperLink_iff]; simp only [neg_lt_neg_iff]

/-- When `f` has no flat edges incident to `x`, `upperLink K f x = ⊥` iff `IsLocalMax K f x`. -/
theorem upperLink_eq_bot_iff_isLocalMax [Fintype V] {f : V → ℝ} {x : V}
    (hne : ∀ w ∈ linkVertices K x, f w ≠ f x) : upperLink K f x = ⊥ ↔ IsLocalMax K f x := by
  refine ⟨fun hbot w hw ↦ ?_, fun hmax ↦ ?_⟩
  · obtain ⟨hw_ne, hw_face⟩ := (mem_linkVertices_iff K).mp hw
    have hnot : ({w} : Finset V) ∉ upperLink K f x := fun h ↦ by rw [hbot] at h; exact h
    rw [mem_upperLink_iff] at hnot; push Not at hnot
    obtain ⟨w', hw', hle⟩ := hnot (PreAbstractSimplicialComplex.mem_link_nonempty.mpr
      ⟨Finset.singleton_nonempty w, Finset.disjoint_singleton.mpr hw_ne,
        by simpa [Finset.union_comm] using hw_face⟩)
    rw [Finset.mem_singleton] at hw'; exact lt_of_le_of_ne (hw' ▸ hle) (hne w hw)
  · refine PreAbstractSimplicialComplex.ext (Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_)
    change σ ∈ upperLink K f x at hσ
    rw [mem_upperLink_iff, PreAbstractSimplicialComplex.mem_link_nonempty,
      Finset.disjoint_singleton_right] at hσ
    obtain ⟨⟨⟨w, hw⟩, hxσ, hσxK⟩, hgt⟩ := hσ
    exact lt_asymm (hgt w hw) (hmax w ((mem_linkVertices_iff K).mpr ⟨fun h ↦ hxσ (h ▸ hw),
      (K.isRelLowerSet_faces hσxK).2 (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right σ (Finset.mem_singleton_self x),
          Finset.singleton_subset_iff.mpr (Finset.mem_union_left {x} hw)⟩)
        (Finset.insert_nonempty x {w})⟩))

/-- When `f` has no flat edges incident to `x`, `lowerLink K f x = ⊥` iff `IsLocalMin K f x`. -/
theorem lowerLink_eq_bot_iff_isLocalMin [Fintype V] {f : V → ℝ} {x : V}
    (hne : ∀ w ∈ linkVertices K x, f w ≠ f x) : lowerLink K f x = ⊥ ↔ IsLocalMin K f x := by
  rw [lowerLink_eq_upperLink_neg]
  exact (upperLink_eq_bot_iff_isLocalMax K (f := fun v ↦ -f v)
    (fun w hw hneg ↦ hne w hw (neg_inj.mp hneg))).trans (forall₂_congr fun _ _ ↦ neg_lt_neg_iff)

/-- Topological criticality signature encoding `criticalityTypeOf`, degeneracy, and 3D PL Morse
index of `x` in `(K, f)` as an integer label. -/
noncomputable def criticalitySignature (f : V → ℝ) (x : V) : ℤ := by
  classical
  exact (((match criticalityTypeOf K f x with
      | .ordinary => 0 | .localMin => 1 | .localMax => 2 | .saddle => 3) +
    4 * (if IsDegenerateCriticalVertex K f x then 1 else 0) +
    8 * ((plMorseIndex3D K f x).elim 4 id) : ℕ) : ℤ)

private lemma nat_encode_inj {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha₁ : a₁ < 4) (ha₂ : a₂ < 4) (hb₁ : b₁ < 2) (hb₂ : b₂ < 2)
    (h : a₁ + 4 * b₁ + 8 * c₁ = a₂ + 4 * b₂ + 8 * c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by omega

private lemma criticality_congr_of_links_eq {f f' : V → ℝ} {x : V}
    (hup : upperLink K f x = upperLink K f' x) (hlo : lowerLink K f x = lowerLink K f' x) :
    criticalityTypeOf K f x = criticalityTypeOf K f' x ∧
      (IsCriticalVertex K f x ↔ IsCriticalVertex K f' x) ∧
      (IsDegenerateCriticalVertex K f x ↔ IsDegenerateCriticalVertex K f' x) ∧
      plMorseIndex3D K f x = plMorseIndex3D K f' x := by
  classical
  have hord := isOrdinaryVertex_congr K hup hlo
  have hcrit : IsCriticalVertex K f x ↔ IsCriticalVertex K f' x := not_congr hord
  refine ⟨?_, hcrit, ?_, ?_⟩
  · dsimp only [criticalityTypeOf]
    by_cases h1 : IsOrdinaryVertex K f x
    · rw [ite_eq_left h1, ite_eq_left (hord.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hord.mpr h1), hlo, hup]
  · rw [isDegenerateCriticalVertex_def, isDegenerateCriticalVertex_def, isCriticalVertex_def,
      isCriticalVertex_def, hord, card_cc_linkSubcomplex_congr hup,
      card_cc_linkSubcomplex_congr hlo]
  · dsimp only [plMorseIndex3D]
    by_cases hc : IsCriticalVertex K f x
    · rw [ite_eq_left hc, ite_eq_left (hcrit.mp hc), hlo, hup]
    · rw [ite_eq_right hc, ite_eq_right (mt hcrit.mpr hc)]

/-- Equal upper and lower links at `x` imply equal `criticalitySignature`. -/
theorem criticalitySignature_eq_of_links_eq {f f' : V → ℝ} {x : V}
    (hup : upperLink K f x = upperLink K f' x) (hlo : lowerLink K f x = lowerLink K f' x) :
    criticalitySignature K f x = criticalitySignature K f' x := by
  classical
  have ⟨ht, _, hd, hi⟩ := criticality_congr_of_links_eq K hup hlo
  simp only [criticalitySignature, ht, hd, hi]

/-- A critical vertex with empty lower link has `plMorseIndex3D` equal to `some 0`. -/
theorem plMorseIndex3D_eq_zero_of_lowerLink_eq_bot {f : V → ℝ} {x : V}
    (hc : IsCriticalVertex K f x) (hlo : lowerLink K f x = ⊥) :
    plMorseIndex3D K f x = some 0 := by
  classical dsimp only [plMorseIndex3D]; rw [ite_eq_left hc, ite_eq_left hlo]

/-- A critical vertex with nonempty lower link and empty upper link has `plMorseIndex3D` equal
to `some 3`. -/
theorem plMorseIndex3D_eq_three_of_upperLink_eq_bot {f : V → ℝ} {x : V}
    (hc : IsCriticalVertex K f x) (hlo : lowerLink K f x ≠ ⊥) (hup : upperLink K f x = ⊥) :
    plMorseIndex3D K f x = some 3 := by
  classical dsimp only [plMorseIndex3D]; rw [ite_eq_left hc, ite_eq_right hlo, ite_eq_left hup]

/-- A critical saddle with 2 connected components in its lower link has `plMorseIndex3D` equal to
`some 1`. -/
theorem plMorseIndex3D_eq_one_of_saddle {f : V → ℝ} {x : V}
    (hc : IsCriticalVertex K f x) (hlo : lowerLink K f x ≠ ⊥) (hup : upperLink K f x ≠ ⊥)
    (hcc : Nat.card (ConnectedComponents (Realization (linkSubcomplex (lowerLink K f x)))) = 2) :
    plMorseIndex3D K f x = some 1 := by
  classical dsimp only [plMorseIndex3D]
  rw [ite_eq_left hc, ite_eq_right hlo, ite_eq_right hup, ite_eq_left hcc]

/-- A critical saddle whose lower link does not have 2 connected components has `plMorseIndex3D`
equal to `some 2`. -/
theorem plMorseIndex3D_eq_two_of_saddle {f : V → ℝ} {x : V}
    (hc : IsCriticalVertex K f x) (hlo : lowerLink K f x ≠ ⊥) (hup : upperLink K f x ≠ ⊥)
    (hcc : Nat.card (ConnectedComponents (Realization (linkSubcomplex (lowerLink K f x)))) ≠ 2) :
    plMorseIndex3D K f x = some 2 := by
  classical dsimp only [plMorseIndex3D]
  rw [ite_eq_left hc, ite_eq_right hlo, ite_eq_right hup, ite_eq_right hcc]

/-- Two scalar fields have identical `criticalitySignature` at `x` iff they share
`criticalityTypeOf`, `IsDegenerateCriticalVertex`, and `plMorseIndex3D` at `x`. -/
theorem criticalitySignature_eq_iff (f f' : V → ℝ) (x : V) :
    criticalitySignature K f x = criticalitySignature K f' x ↔
      criticalityTypeOf K f x = criticalityTypeOf K f' x ∧
        (IsDegenerateCriticalVertex K f x ↔ IsDegenerateCriticalVertex K f' x) ∧
        plMorseIndex3D K f x = plMorseIndex3D K f' x := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨ht, hd, hi⟩ ↦ ?_⟩
  · have hnat := Int.ofNat.inj h
    have hidx : ∀ g : V → ℝ, (IsCriticalVertex K g x → ∃ k < 4, plMorseIndex3D K g x = some k) ∧
        (¬ IsCriticalVertex K g x → plMorseIndex3D K g x = none) := fun g ↦
      ⟨fun hg ↦ ⟨if lowerLink K g x = ⊥ then 0 else if upperLink K g x = ⊥ then 3
          else if Nat.card (ConnectedComponents (Realization (linkSubcomplex (lowerLink K g x))))
            = 2 then 1 else 2,
          by split_ifs <;> omega, by dsimp only [plMorseIndex3D]; exact ite_eq_left hg⟩,
       fun hg ↦ by dsimp only [plMorseIndex3D]; exact ite_eq_right hg⟩
    have h1 := hidx f; have h2 := hidx f'
    have hdeg_lt : ∀ g : V → ℝ, (if IsDegenerateCriticalVertex K g x then 1 else 0) < 2 :=
      fun _ ↦ by split_ifs <;> omega
    have htc_lt : ∀ g : V → ℝ, (match criticalityTypeOf K g x with
        | .ordinary => 0 | .localMin => 1 | .localMax => 2 | .saddle => 3) < 4 :=
      fun g ↦ by cases criticalityTypeOf K g x <;> simp
    have hsplits := nat_encode_inj (htc_lt f) (htc_lt f') (hdeg_lt f) (hdeg_lt f') hnat
    refine ⟨?_, ?_, ?_⟩
    · cases hf : criticalityTypeOf K f x <;> cases hf' : criticalityTypeOf K f' x <;>
        simp [hf, hf'] at hsplits ⊢
    · by_cases hd1 : IsDegenerateCriticalVertex K f x <;>
        by_cases hd2 : IsDegenerateCriticalVertex K f' x <;>
        simp [hd1, hd2] at hsplits ⊢
    · by_cases c1 : IsCriticalVertex K f x <;> by_cases c2 : IsCriticalVertex K f' x
      · obtain ⟨k1, _, hk1⟩ := h1.1 c1; obtain ⟨k2, _, hk2⟩ := h2.1 c2
        rw [hk1, hk2] at hsplits ⊢; simp only [Option.elim_some, id_eq] at hsplits
        rw [hsplits.2.2]
      · obtain ⟨k1, hk1_lt, hk1⟩ := h1.1 c1
        rw [hk1, h2.2 c2] at hsplits
        simp only [Option.elim_some, Option.elim_none, id_eq] at hsplits
        omega
      · obtain ⟨k2, hk2_lt, hk2⟩ := h2.1 c2
        rw [h1.2 c1, hk2] at hsplits
        simp only [Option.elim_some, Option.elim_none, id_eq] at hsplits
        omega
      · rw [h1.2 c1, h2.2 c2]
  · simp only [criticalitySignature, ht, hd, hi]

private lemma links_eq_of_star_congr [Fintype V] {f₁ f₂ : V → ℝ} {x : V}
    (hcongr : ∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) :
    upperLink K f₁ x = upperLink K f₂ x ∧ lowerLink K f₁ x = lowerLink K f₂ x := by
  have hx := hcongr x (self_mem_closedStarVertices K x)
  have hup : ∀ w ∈ linkVertices K x, f₁ x < f₁ w ↔ f₂ x < f₂ w := fun w hw ↦ by
    rw [hx, hcongr w (linkVertices_subset_closedStarVertices K x hw)]
  have hlo : ∀ w ∈ linkVertices K x, (-f₁) x < (-f₁) w ↔ (-f₂) x < (-f₂) w := fun w hw ↦ by
    change -f₁ x < -f₁ w ↔ -f₂ x < -f₂ w
    simp only [neg_lt_neg_iff]
    rw [hx, hcongr w (linkVertices_subset_closedStarVertices K x hw)]
  refine ⟨upperLink_eq_of_lt_iff K hup, ?_⟩
  rw [lowerLink_eq_upperLink_neg, lowerLink_eq_upperLink_neg]
  exact upperLink_eq_of_lt_iff K hlo

/-- Nondegenerate star classifier for PL critical points matching `sec-method.tex`: labels each
vertex by its criticality signature (`criticalityTypeOf`, degeneracy, and 3D Morse index), and
when signatures disagree at `x`, marks `x` together with every link neighbor `y ∈ Lk(x)` whose
strict order relation (`<` or `>`) with `x` changed as bad. -/
noncomputable def criticalPointClassifier [Fintype V] : StarClassifier K where
  label f x := criticalitySignature K f x
  isBad f f' x y :=
    criticalitySignature K f x ≠ criticalitySignature K f' x ∧
      (y = x ∨ (y ∈ linkVertices K x ∧
        (¬ (f x < f y ↔ f' x < f' y) ∨ ¬ (f y < f x ↔ f' y < f' x))))
  correctlyClassified_iff f f' x := by
    refine ⟨fun h ↦ by_contra fun hne ↦ h x (self_mem_closedStarVertices K x)
      ⟨hne, Or.inl rfl⟩, fun h y _ ⟨hne, _⟩ ↦ hne h⟩
  nondegenerate f f' x := by
    rintro ⟨_, _, hne, _⟩
    have hnot : ¬ ∀ z ∈ linkVertices K x,
        (f x < f z ↔ f' x < f' z) ∧ (f z < f x ↔ f' z < f' x) := by
      intro hall
      have hup : upperLink K f x = upperLink K f' x :=
        upperLink_eq_of_lt_iff K fun w hw ↦ (hall w hw).1
      have hlo : lowerLink K f x = lowerLink K f' x := by
        rw [lowerLink_eq_upperLink_neg, lowerLink_eq_upperLink_neg]
        exact upperLink_eq_of_lt_iff K fun w hw ↦ by
          simp only [neg_lt_neg_iff]; exact (hall w hw).2
      have hc := criticality_congr_of_links_eq K hup hlo
      exact hne ((criticalitySignature_eq_iff K f f' x).mpr ⟨hc.1, hc.2.2⟩)
    have hex : ∃ z ∈ linkVertices K x,
        ¬ (f x < f z ↔ f' x < f' z) ∨ ¬ (f z < f x ↔ f' z < f' x) := by
      by_contra hnone; apply hnot; intro z hz
      exact ⟨by_contra fun hc ↦ hnone ⟨z, hz, Or.inl hc⟩,
        by_contra fun hc ↦ hnone ⟨z, hz, Or.inr hc⟩⟩
    obtain ⟨z, hz, hz_bad'⟩ := hex
    by_cases hfz : f' z = f z
    · refine ⟨x, self_mem_closedStarVertices K x, ⟨hne, Or.inl rfl⟩, fun hfx ↦ ?_⟩
      rcases hz_bad' with h | h <;> exact h (by rw [hfx, hfz])
    · exact ⟨z, linkVertices_subset_closedStarVertices K x hz,
        ⟨hne, Or.inr ⟨hz, hz_bad'⟩⟩, hfz⟩
  isBad_congr f f₁ f₂ x hcongr y _ := by
    obtain ⟨hup, hlo⟩ := links_eq_of_star_congr K hcongr
    have hc := criticality_congr_of_links_eq K hup hlo
    have hsig : criticalitySignature K f₁ x = criticalitySignature K f₂ x :=
      (criticalitySignature_eq_iff K f₁ f₂ x).mpr ⟨hc.1, hc.2.2⟩
    have hx12 : f₁ x = f₂ x := hcongr x (self_mem_closedStarVertices K x)
    refine and_congr (by rw [hsig]) (or_congr Iff.rfl (and_congr_right fun hy ↦ ?_))
    rw [hx12, hcongr y (linkVertices_subset_closedStarVertices K x hy)]

/-- Equality of `criticalPointClassifier` labels at `x` iff `f` and `f'` agree on
`criticalityTypeOf`, `IsDegenerateCriticalVertex`, and `plMorseIndex3D` at `x`. -/
theorem criticalPointClassifier_label_eq_iff [Fintype V] (f f' : V → ℝ) (x : V) :
    (criticalPointClassifier K).label f x = (criticalPointClassifier K).label f' x ↔
      criticalityTypeOf K f x = criticalityTypeOf K f' x ∧
        (IsDegenerateCriticalVertex K f x ↔ IsDegenerateCriticalVertex K f' x) ∧
        plMorseIndex3D K f x = plMorseIndex3D K f' x :=
  criticalitySignature_eq_iff K f f' x

/-- Equal `criticalPointClassifier` labels unconditionally preserve `criticalityTypeOf`. -/
theorem criticalityTypeOf_eq_of_label_eq [Fintype V] {f f' : V → ℝ} {x : V}
    (hlbl : (criticalPointClassifier K).label f x = (criticalPointClassifier K).label f' x) :
    criticalityTypeOf K f x = criticalityTypeOf K f' x :=
  ((criticalPointClassifier_label_eq_iff K f f' x).mp hlbl).1

/-- Equal `criticalPointClassifier` labels unconditionally preserve `IsCriticalVertex`. -/
theorem isCriticalVertex_iff_of_label_eq [Fintype V] {f f' : V → ℝ} {x : V}
    (hlbl : (criticalPointClassifier K).label f x = (criticalPointClassifier K).label f' x) :
    IsCriticalVertex K f x ↔ IsCriticalVertex K f' x := by
  have h := criticalityTypeOf_eq_of_label_eq K hlbl
  change ¬ IsOrdinaryVertex K f x ↔ ¬ IsOrdinaryVertex K f' x
  rw [← criticalityTypeOf_eq_ordinary_iff, ← criticalityTypeOf_eq_ordinary_iff, h]

/-- Equal `criticalPointClassifier` labels unconditionally preserve degeneracy and 3D Morse
index. -/
theorem degenerate_and_index_eq_of_label_eq [Fintype V] {f f' : V → ℝ} {x : V}
    (hlbl : (criticalPointClassifier K).label f x = (criticalPointClassifier K).label f' x) :
    (IsDegenerateCriticalVertex K f x ↔ IsDegenerateCriticalVertex K f' x) ∧
      plMorseIndex3D K f x = plMorseIndex3D K f' x :=
  ((criticalPointClassifier_label_eq_iff K f f' x).mp hlbl).2

/-- **Critical Point Preservation**: Running `featureZPipeline` with `criticalPointClassifier K`
enforces `ξ` and unconditionally preserves criticality types, critical vertices, degeneracy, and
3D Morse indices without assuming injectivity of the input or compressed fields. -/
theorem criticalPoints_preserved_featureZ [Fintype V] {L U f : V → ℝ} (g : V → ℝ) {ξ : ℝ}
    (P : ℕ) (hξ : 0 ≤ ξ) (hL : ∀ x, f x - ξ ≤ L x) (hU : ∀ x, U x ≤ f x + ξ) :
    let st := featureZPipeline K (criticalPointClassifier K) L U f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, criticalityTypeOf K st.val x = criticalityTypeOf K f x) ∧
    (∀ x : V, IsCriticalVertex K st.val x ↔ IsCriticalVertex K f x) ∧
    (∀ x : V, IsDegenerateCriticalVertex K st.val x ↔ IsDegenerateCriticalVertex K f x) ∧
    (∀ x : V, plMorseIndex3D K st.val x = plMorseIndex3D K f x) := by
  obtain ⟨_, _, hlbl, herr, hpl⟩ :=
    featureZPipeline_spec K (criticalPointClassifier K) g P hξ hL hU
  exact ⟨herr, hpl, fun x ↦ (criticalityTypeOf_eq_of_label_eq K (hlbl x)).symm,
    fun x ↦ (isCriticalVertex_iff_of_label_eq K (hlbl x)).symm,
    fun x ↦ (degenerate_and_index_eq_of_label_eq K (hlbl x)).1.symm,
    fun x ↦ (degenerate_and_index_eq_of_label_eq K (hlbl x)).2.symm⟩

end CriticalPoints

section MorseSmaleSegmentation

/-- Tie-broken linear order on `V` used for steepest-ascent/descent integral lines. -/
@[instance_reducible]
noncomputable def ascentLinearOrder {V : Type*} [DecidableEq V] [Fintype V]
    (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ) : LinearOrder V where
  le u v := f u < f v ∨ (f u = f v ∧ (e u : ℕ) ≤ (e v : ℕ))
  lt u v := f u < f v ∨ (f u = f v ∧ (e u : ℕ) < (e v : ℕ))
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, e1⟩ <;> rcases hbc with h2 | ⟨h2, e2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, e1.trans e2⟩
  lt_iff_le_not_ge a b := ⟨fun h ↦ h.elim
    (fun hlt ↦ ⟨Or.inl hlt, fun h2 ↦ h2.elim (lt_asymm hlt) fun h' ↦ lt_irrefl _ (h'.1 ▸ hlt)⟩)
    (fun ⟨heq, eab⟩ ↦ ⟨Or.inr ⟨heq, eab.le⟩, fun h2 ↦ h2.elim (fun h' ↦ lt_irrefl _ (heq ▸ h'))
      fun h' ↦ absurd eab (not_lt_of_ge h'.2)⟩),
    fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun ⟨heq, eab⟩ ↦
      Or.inr ⟨heq, lt_of_le_of_ne eab fun eeq ↦ h2 (Or.inr ⟨heq.symm, eeq.symm.le⟩)⟩⟩
  le_antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨h1, e1⟩ <;> rcases hba with h2 | ⟨h2, e2⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (lt_irrefl _ (h2 ▸ h1))
    · exact False.elim (lt_irrefl _ (h1 ▸ h2))
    · exact e.injective (Fin.ext (le_antisymm e1 e2))
  le_total a b := (lt_trichotomy (f a) (f b)).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦ h.elim
    (fun heq ↦ (le_total (e a : ℕ) (e b : ℕ)).imp
      (fun h' ↦ Or.inr ⟨heq, h'⟩) (fun h' ↦ Or.inr ⟨heq.symm, h'⟩))
    (fun h ↦ Or.inr (Or.inl h))
  toDecidableLE := Classical.decRel _
  toDecidableEq := inferInstance
  toDecidableLT := Classical.decRel _

/-- The strict order of `ascentLinearOrder e f` coincides with `sosRel e f`. -/
theorem ascentLinearOrder_lt_iff_sosRel {V : Type*} [DecidableEq V] [Fintype V]
    (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ) (u v : V) :
    (ascentLinearOrder e f).lt u v ↔ sosRel e f u v :=
  Iff.rfl

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]
  (e : V ≃ Fin (Fintype.card V))

/-- Canonical steepest-ascent neighbor of `x` in `Lk^+(x)`, or `x` when `Lk^+(x)` is empty. -/
noncomputable def forwardStep (f : V → ℝ) (x : V) : V :=
  if h : (aboveLinkVertices K f x).Nonempty then
    @Finset.max' V (ascentLinearOrder e f) (aboveLinkVertices K f x) h
  else x

/-- Evaluation of `forwardStep` when `aboveLinkVertices K f x` is nonempty. -/
theorem forwardStep_of_nonempty {f : V → ℝ} {x : V}
    (hne : (aboveLinkVertices K f x).Nonempty) :
    forwardStep K e f x =
      @Finset.max' V (ascentLinearOrder e f) (aboveLinkVertices K f x) hne :=
  dite_eq_left hne

/-- Canonical steepest-descent neighbor of `x` in `Lk^-(x)`, or `x` when `Lk^-(x)` is empty. -/
noncomputable def backwardStep (f : V → ℝ) (x : V) : V :=
  forwardStep K (e.trans Fin.revPerm) (fun v ↦ -f v) x

private lemma aboveLinkVertices_neg (f : V → ℝ) (x : V) :
    aboveLinkVertices K (fun v ↦ -f v) x = belowLinkVertices K f x := by
  ext w; simp [mem_aboveLinkVertices_iff, mem_belowLinkVertices_iff]

private lemma forwardStep_mem_above {f : V → ℝ} {x : V}
    (h : (aboveLinkVertices K f x).Nonempty) : forwardStep K e f x ∈ aboveLinkVertices K f x := by
  dsimp only [forwardStep]; rw [dite_eq_left h]
  exact @Finset.max'_mem V (ascentLinearOrder e f) (aboveLinkVertices K f x) h

/-- Every vertex reached by `forwardStep` belongs to `closedStarVertices K x`. -/
theorem forwardStep_mem_closedStar (f : V → ℝ) (x : V) :
    forwardStep K e f x ∈ closedStarVertices K x := by
  by_cases h : (aboveLinkVertices K f x).Nonempty
  · exact linkVertices_subset_closedStarVertices K x
      ((mem_aboveLinkVertices_iff K).mp (forwardStep_mem_above K e h)).1
  · dsimp only [forwardStep]; rw [dite_eq_right h]; exact self_mem_closedStarVertices K x

/-- Every vertex reached by `backwardStep` belongs to `closedStarVertices K x`. -/
theorem backwardStep_mem_closedStar (f : V → ℝ) (x : V) :
    backwardStep K e f x ∈ closedStarVertices K x :=
  forwardStep_mem_closedStar K (e.trans Fin.revPerm) (fun v ↦ -f v) x

/-- `forwardStep K e f x = x` iff `aboveLinkVertices K f x = ∅`. -/
theorem forwardStep_eq_self_iff (f : V → ℝ) (x : V) :
    forwardStep K e f x = x ↔ aboveLinkVertices K f x = ∅ := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun hempty ↦ by
    dsimp only [forwardStep]; rw [dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hempty)]⟩
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hmem := forwardStep_mem_above K e ⟨w, hw⟩
  rw [heq, mem_aboveLinkVertices_iff, mem_linkVertices_iff] at hmem; exact hmem.1.1 rfl

/-- `backwardStep K e f x = x` iff `belowLinkVertices K f x = ∅`. -/
theorem backwardStep_eq_self_iff (f : V → ℝ) (x : V) :
    backwardStep K e f x = x ↔ belowLinkVertices K f x = ∅ := by
  rw [backwardStep, forwardStep_eq_self_iff, aboveLinkVertices_neg]

/-- If `forwardStep K e f x ≠ x`, then `f` strictly increases along the step. -/
theorem lt_forwardStep_of_ne {f : V → ℝ} {x : V} (hne : forwardStep K e f x ≠ x) :
    f x < f (forwardStep K e f x) :=
  ((mem_aboveLinkVertices_iff K).mp (forwardStep_mem_above K e
    (Finset.nonempty_iff_ne_empty.mpr (mt (forwardStep_eq_self_iff K e f x).mpr hne)))).2

/-- If `backwardStep K e f x ≠ x`, then `f` strictly decreases along the step. -/
theorem backwardStep_lt_of_ne {f : V → ℝ} {x : V} (hne : backwardStep K e f x ≠ x) :
    f (backwardStep K e f x) < f x :=
  neg_lt_neg_iff.mp (lt_forwardStep_of_ne K (e.trans Fin.revPerm) (f := fun v ↦ -f v) hne)

private lemma forwardStep_le_of_mem {f : V → ℝ} {x w : V} (hw : w ∈ aboveLinkVertices K f x) :
    f w < f (forwardStep K e f x) ∨
      (f w = f (forwardStep K e f x) ∧ (e w : ℕ) ≤ (e (forwardStep K e f x) : ℕ)) := by
  dsimp only [forwardStep]; rw [dite_eq_left ⟨w, hw⟩]
  exact @Finset.le_max' V (ascentLinearOrder e f) (aboveLinkVertices K f x) w hw

private lemma forwardStep_not_all_eq_of_ne {f f' : V → ℝ} {x : V}
    (hne : forwardStep K e f x ≠ forwardStep K e f' x) :
    ¬ (f' x = f x ∧ f' (forwardStep K e f x) = f (forwardStep K e f x) ∧
      f' (forwardStep K e f' x) = f (forwardStep K e f' x)) := by
  rintro ⟨hfx, hfy, hfy'⟩
  set y := forwardStep K e f x; set y' := forwardStep K e f' x
  have mem_tr : ∀ {g₁ g₂ : V → ℝ} {z : V}, g₂ x = g₁ x → g₂ z = g₁ z →
      z ∈ aboveLinkVertices K g₁ x → z ∈ aboveLinkVertices K g₂ x := fun hx hz hm ↦
    (mem_aboveLinkVertices_iff K).mpr ⟨((mem_aboveLinkVertices_iff K).mp hm).1,
      by rw [hx, hz]; exact ((mem_aboveLinkVertices_iff K).mp hm).2⟩
  have ne_ab : ∀ g, forwardStep K e g x ≠ x → (aboveLinkVertices K g x).Nonempty := fun g hz ↦
    Finset.nonempty_iff_ne_empty.mpr (mt (forwardStep_eq_self_iff K e g x).mpr hz)
  by_cases hyx : y = x
  · have hy'f := mem_tr hfx.symm hfy'.symm
      (forwardStep_mem_above K e (ne_ab f' fun h ↦ hne (hyx.trans h.symm)))
    rw [(forwardStep_eq_self_iff K e f x).mp hyx] at hy'f; exact Finset.notMem_empty y' hy'f
  · by_cases hy'x : y' = x
    · have hyf' := mem_tr hfx hfy
        (forwardStep_mem_above K e (ne_ab f fun h ↦ hne (h.trans hy'x.symm)))
      rw [(forwardStep_eq_self_iff K e f' x).mp hy'x] at hyf'; exact Finset.notMem_empty y hyf'
    · have h1 : f y' < f y ∨ (f y' = f y ∧ (e y' : ℕ) ≤ (e y : ℕ)) := forwardStep_le_of_mem K e
        (mem_tr hfx.symm hfy'.symm (forwardStep_mem_above K e (ne_ab f' hy'x)))
      have h2 : f' y < f' y' ∨ (f' y = f' y' ∧ (e y : ℕ) ≤ (e y' : ℕ)) := forwardStep_le_of_mem K e
        (mem_tr hfx hfy (forwardStep_mem_above K e (ne_ab f hyx)))
      rw [hfy, hfy'] at h2
      rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
      · exact lt_asymm h1 h2
      · exact absurd (e2 ▸ h1) (lt_irrefl _)
      · exact absurd (e1 ▸ h2) (lt_irrefl _)
      · exact hne (e.injective (Fin.ext (le_antisymm l2 l1)))

private lemma backwardStep_not_all_eq_of_ne {f f' : V → ℝ} {x : V}
    (hne : backwardStep K e f x ≠ backwardStep K e f' x) :
    ¬ (f' x = f x ∧ f' (backwardStep K e f x) = f (backwardStep K e f x) ∧
      f' (backwardStep K e f' x) = f (backwardStep K e f' x)) := by
  simpa only [backwardStep, neg_inj] using forwardStep_not_all_eq_of_ne K (e.trans Fin.revPerm)
    (f := fun v ↦ -f v) (f' := fun v ↦ -f' v) hne

private lemma forwardStep_congr_star {f₁ f₂ : V → ℝ} {x : V}
    (hcongr : ∀ z ∈ closedStarVertices K x, f₁ z = f₂ z) :
    forwardStep K e f₁ x = forwardStep K e f₂ x := by_contra fun hne ↦
  forwardStep_not_all_eq_of_ne K e hne ⟨(hcongr x (self_mem_closedStarVertices K x)).symm,
    (hcongr _ (forwardStep_mem_closedStar K e f₁ x)).symm,
    (hcongr _ (forwardStep_mem_closedStar K e f₂ x)).symm⟩

private lemma backwardStep_congr_star {f₁ f₂ : V → ℝ} {x : V} (h : ∀ z ∈ closedStarVertices K x,
    f₁ z = f₂ z) : backwardStep K e f₁ x = backwardStep K e f₂ x :=
  forwardStep_congr_star K (e.trans Fin.revPerm) (fun z hz ↦ congrArg Neg.neg (h z hz))

/-- Iterated forward (steepest-ascent) PL integral line starting at `x` for `n` steps. -/
noncomputable def forwardIntegralLine (f : V → ℝ) (x : V) (n : ℕ) : V :=
  (forwardStep K e f)^[n] x

/-- Iterated backward (steepest-descent) PL integral line starting at `x` for `n` steps. -/
noncomputable def backwardIntegralLine (f : V → ℝ) (x : V) (n : ℕ) : V :=
  (backwardStep K e f)^[n] x

/-- At `n = 0`, `forwardIntegralLine` equals `x`. -/
@[simp] theorem forwardIntegralLine_zero (f : V → ℝ) (x : V) :
    forwardIntegralLine K e f x 0 = x := rfl

/-- At `n = 0`, `backwardIntegralLine` equals `x`. -/
@[simp] theorem backwardIntegralLine_zero (f : V → ℝ) (x : V) :
    backwardIntegralLine K e f x 0 = x := rfl

/-- Step recurrence for `forwardIntegralLine`. -/
@[simp] theorem forwardIntegralLine_succ (f : V → ℝ) (x : V) (n : ℕ) :
    forwardIntegralLine K e f x (n + 1) = forwardStep K e f (forwardIntegralLine K e f x n) :=
  Function.iterate_succ_apply' (forwardStep K e f) n x

/-- Step recurrence for `backwardIntegralLine`. -/
@[simp] theorem backwardIntegralLine_succ (f : V → ℝ) (x : V) (n : ℕ) :
    backwardIntegralLine K e f x (n + 1) = backwardStep K e f (backwardIntegralLine K e f x n) :=
  Function.iterate_succ_apply' (backwardStep K e f) n x

/-- Terminal vertex of the forward integral line from `x`. -/
noncomputable def forwardTerminal (f : V → ℝ) (x : V) : V :=
  forwardIntegralLine K e f x (Fintype.card V)

/-- Definitional equation for `forwardIntegralLine`. -/
theorem forwardIntegralLine_def (f : V → ℝ) (x : V) (n : ℕ) :
    forwardIntegralLine K e f x n = (forwardStep K e f)^[n] x :=
  rfl

/-- Definitional equation for `forwardTerminal`. -/
theorem forwardTerminal_def (f : V → ℝ) (x : V) :
    forwardTerminal K e f x = forwardIntegralLine K e f x (Fintype.card V) :=
  rfl

/-- Terminal vertex of the backward integral line from `x`. -/
noncomputable def backwardTerminal (f : V → ℝ) (x : V) : V :=
  backwardIntegralLine K e f x (Fintype.card V)

private lemma exists_forwardStep_fixed (f : V → ℝ) (x : V) :
    ∃ m < Fintype.card V,
      forwardStep K e f (forwardIntegralLine K e f x m) = forwardIntegralLine K e f x m := by
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card V + 1) ↦ forwardIntegralLine K e f x k) (by simp)
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
  by_contra hnot; push Not at hnot
  have hmono : ∀ d : ℕ, (i : ℕ) + d ≤ (j : ℕ) →
      f (forwardIntegralLine K e f x i) ≤ f (forwardIntegralLine K e f x ((i : ℕ) + d)) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; rw [← Nat.add_assoc, forwardIntegralLine_succ]
      exact le_trans (ih (by omega)) (lt_forwardStep_of_ne K e (hnot _ (by omega))).le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij_lt
  have hj_eq : (j : ℕ) = (i : ℕ) + k + 1 := by omega
  have hlt2 : f (forwardIntegralLine K e f x ((i : ℕ) + k)) < f (forwardIntegralLine K e f x j) :=
    by rw [hj_eq, forwardIntegralLine_succ]; exact lt_forwardStep_of_ne K e (hnot _ (by omega))
  exact absurd (heq ▸ lt_of_le_of_lt (hmono k (by omega)) hlt2) (lt_irrefl _)

/-- Every forward integral line stabilizes at `forwardTerminal` for all `n ≥ Fintype.card V`. -/
theorem forwardIntegralLine_eq_forwardTerminal (f : V → ℝ) (x : V) {n : ℕ}
    (hn : Fintype.card V ≤ n) : forwardIntegralLine K e f x n = forwardTerminal K e f x := by
  obtain ⟨m, hm, hfix⟩ := exists_forwardStep_fixed K e f x
  have hiter : ∀ k : ℕ, m ≤ k → forwardIntegralLine K e f x k = forwardIntegralLine K e f x m := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [forwardIntegralLine, Nat.add_comm, Function.iterate_add_apply]
    exact Function.iterate_fixed hfix d
  exact (hiter n (le_trans hm.le hn)).trans (hiter (Fintype.card V) hm.le).symm

/-- Every backward integral line stabilizes at `backwardTerminal` for all `n ≥ Fintype.card V`. -/
theorem backwardIntegralLine_eq_backwardTerminal (f : V → ℝ) (x : V) {n : ℕ}
    (hn : Fintype.card V ≤ n) : backwardIntegralLine K e f x n = backwardTerminal K e f x :=
  forwardIntegralLine_eq_forwardTerminal K (e.trans Fin.revPerm) (fun v ↦ -f v) x hn

/-- `forwardTerminal K e f x` has empty `aboveLinkVertices`. -/
theorem forwardTerminal_aboveLinkVertices_eq_empty (f : V → ℝ) (x : V) :
    aboveLinkVertices K f (forwardTerminal K e f x) = ∅ := by
  rw [← forwardStep_eq_self_iff K e f]
  exact (forwardIntegralLine_succ K e f x (Fintype.card V)).symm.trans
    (forwardIntegralLine_eq_forwardTerminal K e f x (Nat.le_succ _))

/-- `backwardTerminal K e f x` has empty `belowLinkVertices`. -/
theorem backwardTerminal_belowLinkVertices_eq_empty (f : V → ℝ) (x : V) :
    belowLinkVertices K f (backwardTerminal K e f x) = ∅ :=
  (aboveLinkVertices_neg K f _).symm.trans
    (forwardTerminal_aboveLinkVertices_eq_empty K (e.trans Fin.revPerm) (fun v ↦ -f v) x)

/-- For a vertex-injective field `f`, `forwardTerminal K e f x` is a strict local maximum. -/
theorem isLocalMax_forwardTerminal {f : V → ℝ} (hinj : Function.Injective f) (x : V) :
    IsLocalMax K f (forwardTerminal K e f x) := fun w hw ↦ by
  have hnot : w ∉ aboveLinkVertices K f (forwardTerminal K e f x) :=
    (forwardTerminal_aboveLinkVertices_eq_empty K e f x).symm ▸ Finset.notMem_empty w
  rw [mem_aboveLinkVertices_iff] at hnot; push Not at hnot
  exact lt_of_le_of_ne (hnot hw) fun h ↦ ((mem_linkVertices_iff K).mp hw).1 (hinj h)

/-- For a vertex-injective field `f`, `backwardTerminal K e f x` is a strict local minimum. -/
theorem isLocalMin_backwardTerminal {f : V → ℝ} (hinj : Function.Injective f) (x : V) :
    IsLocalMin K f (backwardTerminal K e f x) := fun w hw ↦ neg_lt_neg_iff.mp
  (isLocalMax_forwardTerminal K (e.trans Fin.revPerm) (fun _ _ h ↦ hinj (neg_inj.mp h)) x w hw)

/-- Two vertices `x, y` lie in the same PL Morse–Smale cell if their backward and forward integral
lines terminate at the same `(minimum, maximum)` pair. -/
def SameMorseSmaleCell (f : V → ℝ) (x y : V) : Prop :=
  backwardTerminal K e f x = backwardTerminal K e f y ∧
    forwardTerminal K e f x = forwardTerminal K e f y

/-- Definitional equation for `SameMorseSmaleCell`. -/
theorem sameMorseSmaleCell_def (f : V → ℝ) (x y : V) : SameMorseSmaleCell K e f x y ↔
    backwardTerminal K e f x = backwardTerminal K e f y ∧
      forwardTerminal K e f x = forwardTerminal K e f y := Iff.rfl

/-- `SameMorseSmaleCell` is an equivalence relation partitioning `V`. -/
theorem equivalence_sameMorseSmaleCell (f : V → ℝ) : Equivalence (SameMorseSmaleCell K e f) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Nondegenerate star classifier for PL Morse–Smale segmentation via steepest ascent/descent. -/
noncomputable def morseSmaleClassifier : StarClassifier K where
  label f x :=
    ((Nat.pair (e (forwardStep K e f x) : ℕ) (e (backwardStep K e f x) : ℕ) : ℕ) : ℤ)
  isBad f f' x z := (forwardStep K e f x ≠ forwardStep K e f' x ∧
      (z = x ∨ z = forwardStep K e f x ∨ z = forwardStep K e f' x)) ∨
    (backwardStep K e f x ≠ backwardStep K e f' x ∧
      (z = x ∨ z = backwardStep K e f x ∨ z = backwardStep K e f' x))
  correctlyClassified_iff f f' x := by
    simp only [Nat.cast_inj, Nat.pair_eq_pair, Fin.val_inj, Equiv.apply_eq_iff_eq]
    refine ⟨fun h ↦ ?_, fun ⟨hf, hb⟩ z _ ↦ by simp [hf, hb]⟩
    have hx := h x (self_mem_closedStarVertices K x); push Not at hx
    exact ⟨by_contra fun hne ↦ (hx.1 hne).1 rfl, by_contra fun hne ↦ (hx.2 hne).1 rfl⟩
  nondegenerate f f' x := by
    have witness : ∀ (st : (V → ℝ) → V → V), (∀ g y, st g y ∈ closedStarVertices K y) →
        (∀ {g g' y}, st g y ≠ st g' y →
          ¬ (g' y = g y ∧ g' (st g y) = g (st g y) ∧ g' (st g' y) = g (st g' y))) →
        st f x ≠ st f' x → ∃ w ∈ closedStarVertices K x,
          (st f x ≠ st f' x ∧ (w = x ∨ w = st f x ∨ w = st f' x)) ∧ f' w ≠ f w :=
      fun st hmem hnot hne ↦ if hfx : f' x = f x then if hfy : f' (st f x) = f (st f x) then
        ⟨st f' x, hmem f' x, ⟨hne, Or.inr (Or.inr rfl)⟩, fun h ↦ hnot hne ⟨hfx, hfy, h⟩⟩
        else ⟨st f x, hmem f x, ⟨hne, Or.inr (Or.inl rfl)⟩, hfy⟩
      else ⟨x, self_mem_closedStarVertices K x, ⟨hne, Or.inl rfl⟩, hfx⟩
    rintro ⟨z, _, ⟨hne, _⟩ | ⟨hne, _⟩⟩
    · obtain ⟨w, hw, hb, hf⟩ := witness (forwardStep K e) (forwardStep_mem_closedStar K e)
        (forwardStep_not_all_eq_of_ne K e) hne
      exact ⟨w, hw, Or.inl hb, hf⟩
    · obtain ⟨w, hw, hb, hf⟩ := witness (backwardStep K e) (backwardStep_mem_closedStar K e)
        (backwardStep_not_all_eq_of_ne K e) hne
      exact ⟨w, hw, Or.inr hb, hf⟩
  isBad_congr f f₁ f₂ x hcongr z _ := by
    rw [forwardStep_congr_star K e hcongr, backwardStep_congr_star K e hcongr]

/-- Equality of `morseSmaleClassifier` labels at `x` iff both `forwardStep` and `backwardStep`
agree at `x`. -/
theorem morseSmaleClassifier_label_eq_iff (f f' : V → ℝ) (x : V) :
    (morseSmaleClassifier K e).label f x = (morseSmaleClassifier K e).label f' x ↔
      forwardStep K e f x = forwardStep K e f' x ∧
        backwardStep K e f x = backwardStep K e f' x := by simp [morseSmaleClassifier, Fin.val_inj]

omit [DecidableEq V] [Fintype V] in
private lemma integralLine_eq_of_step_eq (step₁ step₂ : V → V)
    (h : ∀ z : V, step₁ z = step₂ z) (x : V) (n : ℕ) : step₁^[n] x = step₂^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

/-- Global agreement of `morseSmaleClassifier` labels implies identical `forwardTerminal` maxima. -/
theorem forwardTerminal_eq_of_label_eq {f f' : V → ℝ}
    (hlbl : ∀ z : V, (morseSmaleClassifier K e).label f z =
      (morseSmaleClassifier K e).label f' z) (x : V) :
    forwardTerminal K e f x = forwardTerminal K e f' x :=
  integralLine_eq_of_step_eq (forwardStep K e f) (forwardStep K e f')
    (fun z ↦ ((morseSmaleClassifier_label_eq_iff K e f f' z).mp (hlbl z)).1) x (Fintype.card V)

/-- Global agreement of `morseSmaleClassifier` labels implies identical `backwardTerminal`
minima. -/
theorem backwardTerminal_eq_of_label_eq {f f' : V → ℝ}
    (hlbl : ∀ z : V, (morseSmaleClassifier K e).label f z =
      (morseSmaleClassifier K e).label f' z) (x : V) :
    backwardTerminal K e f x = backwardTerminal K e f' x :=
  integralLine_eq_of_step_eq (backwardStep K e f) (backwardStep K e f')
    (fun z ↦ ((morseSmaleClassifier_label_eq_iff K e f f' z).mp (hlbl z)).2) x (Fintype.card V)

/-- **PL Morse–Smale Segmentation Preservation**: Running `featureZPipeline` with
`morseSmaleClassifier K e` enforces `ξ` and preserves terminal extrema and Morse–Smale cells. -/
theorem morseSmaleSegmentation_preserved_featureZ {L U f : V → ℝ} (g : V → ℝ) {ξ : ℝ} (P : ℕ)
    (hξ : 0 ≤ ξ) (hL : ∀ x, f x - ξ ≤ L x) (hU : ∀ x, U x ≤ f x + ξ) :
    let st := featureZPipeline K (morseSmaleClassifier K e) L U f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, forwardTerminal K e st.val x = forwardTerminal K e f x) ∧
    (∀ x : V, backwardTerminal K e st.val x = backwardTerminal K e f x) ∧
    (∀ x y : V, SameMorseSmaleCell K e st.val x y ↔ SameMorseSmaleCell K e f x y) := by
  obtain ⟨_, _, hlbl, herr, hpl⟩ := featureZPipeline_spec K (morseSmaleClassifier K e) g P hξ hL hU
  refine ⟨herr, hpl, fun x ↦ (forwardTerminal_eq_of_label_eq K e hlbl x).symm,
    fun x ↦ (backwardTerminal_eq_of_label_eq K e hlbl x).symm, fun x y ↦ ?_⟩
  simp only [sameMorseSmaleCell_def, forwardTerminal_eq_of_label_eq K e hlbl,
    backwardTerminal_eq_of_label_eq K e hlbl]

end MorseSmaleSegmentation

section LocalOrder

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Nondegenerate star classifier for local order and boundary-safe dual link bitmasks. -/
noncomputable def localOrderClassifier : StarClassifier K where
  label f x := ((Nat.pair (Equiv.intEquivNat (starBitmask (linkVertices K x) (fun y ↦ f x < f y)))
    (Equiv.intEquivNat (starBitmask (linkVertices K x) (fun y ↦ f y < f x))) : ℕ) : ℤ)
  isBad f f' x y := (y ∈ linkVertices K x ∧ (¬ (f x < f y ↔ f' x < f' y) ∨
    ¬ (f y < f x ↔ f' y < f' x))) ∨ (y = x ∧ ∃ z ∈ linkVertices K x,
    ¬ (f x < f z ↔ f' x < f' z) ∨ ¬ (f z < f x ↔ f' z < f' x))
  correctlyClassified_iff f f' x := by
    simp only [Nat.cast_inj, Nat.pair_eq_pair, Equiv.apply_eq_iff_eq, starBitmask_eq_iff]
    refine ⟨fun h ↦ ⟨fun y hy ↦ by_contra fun hne ↦ h y
      (linkVertices_subset_closedStarVertices K x hy) (Or.inl ⟨hy, Or.inl hne⟩), fun y hy ↦
      by_contra fun hne ↦ h y (linkVertices_subset_closedStarVertices K x hy)
        (Or.inl ⟨hy, Or.inr hne⟩)⟩, fun ⟨h1, h2⟩ y _ hbad ↦ ?_⟩
    rcases hbad with ⟨hy, h | h⟩ | ⟨_, z, hz, h | h⟩ <;>
      [exact h (h1 y hy); exact h (h2 y hy); exact h (h1 z hz); exact h (h2 z hz)]
  nondegenerate f f' x := by
    have wit : ∀ z ∈ linkVertices K x, ¬ (f x < f z ↔ f' x < f' z) ∨
        ¬ (f z < f x ↔ f' z < f' x) → ∃ w ∈ closedStarVertices K x, ((w ∈ linkVertices K x ∧
        (¬ (f x < f w ↔ f' x < f' w) ∨ ¬ (f w < f x ↔ f' w < f' x))) ∨ (w = x ∧ ∃ u ∈
        linkVertices K x, ¬ (f x < f u ↔ f' x < f' u) ∨ ¬ (f u < f x ↔ f' u < f' x))) ∧
        f' w ≠ f w := fun z hz hne ↦
      if hfz : f' z = f z then ⟨x, self_mem_closedStarVertices K x, Or.inr ⟨rfl, z, hz, hne⟩,
        fun hfx ↦ by rcases hne with h | h <;> exact h (by rw [hfx, hfz])⟩
      else ⟨z, linkVertices_subset_closedStarVertices K x hz, Or.inl ⟨hz, hne⟩, hfz⟩
    rintro ⟨y, _, ⟨hyL, hne⟩ | ⟨rfl, z, hzL, hne⟩⟩
    · exact wit y hyL hne
    · exact wit z hzL hne
  isBad_congr f f₁ f₂ x hcongr y _ := by
    have hx12 : f₁ x = f₂ x := hcongr x (self_mem_closedStarVertices K x)
    refine or_congr (and_congr_right fun hy ↦ by
        rw [hx12, hcongr y (linkVertices_subset_closedStarVertices K x hy)])
      (and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun hz ↦ by
        rw [hx12, hcongr z (linkVertices_subset_closedStarVertices K x hz)])

/-- Equality of `localOrderClassifier` labels at `x` iff `(f x < f y ↔ f' x < f' y)` and
`(f y < f x ↔ f' y < f' x)` for all `y ∈ linkVertices K x`. -/
theorem localOrderClassifier_label_eq_iff (f f' : V → ℝ) (x : V) :
    (localOrderClassifier K).label f x = (localOrderClassifier K).label f' x ↔
      ∀ y ∈ linkVertices K x, (f x < f y ↔ f' x < f' y) ∧ (f y < f x ↔ f' y < f' x) := by
  simp only [localOrderClassifier, Nat.cast_inj, Nat.pair_eq_pair, Equiv.apply_eq_iff_eq,
    starBitmask_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ y hy ↦ ⟨h1 y hy, h2 y hy⟩,
    fun h ↦ ⟨fun y hy ↦ (h y hy).1, fun y hy ↦ (h y hy).2⟩⟩

/-- Boundary-safe dual-bitmask criticality preservation: equal `localOrderClassifier` labels
preserve `upperLink`, `lowerLink`, `criticalityTypeOf`, `IsCriticalVertex`,
`IsDegenerateCriticalVertex`, and `plMorseIndex3D` without requiring local injectivity. -/
theorem criticalityTypeOf_eq_of_localOrderLabel_eq {f f' : V → ℝ} {x : V}
    (hlbl : (localOrderClassifier K).label f x = (localOrderClassifier K).label f' x) :
    upperLink K f x = upperLink K f' x ∧ lowerLink K f x = lowerLink K f' x ∧
      criticalityTypeOf K f x = criticalityTypeOf K f' x ∧
      (IsCriticalVertex K f x ↔ IsCriticalVertex K f' x) ∧
      (IsDegenerateCriticalVertex K f x ↔ IsDegenerateCriticalVertex K f' x) ∧
      plMorseIndex3D K f x = plMorseIndex3D K f' x := by
  have hord := (localOrderClassifier_label_eq_iff K f f' x).mp hlbl
  have hup : upperLink K f x = upperLink K f' x :=
    upperLink_eq_of_lt_iff K fun w hw ↦ (hord w hw).1
  have hlo : lowerLink K f x = lowerLink K f' x := by
    rw [lowerLink_eq_upperLink_neg, lowerLink_eq_upperLink_neg]
    exact upperLink_eq_of_lt_iff K fun w hw ↦
      neg_lt_neg_iff.trans ((hord w hw).2.trans neg_lt_neg_iff.symm)
  exact ⟨hup, hlo, criticality_congr_of_links_eq K hup hlo⟩

/-- **Local Order Preservation**: Running `featureZPipeline` with `localOrderClassifier K`
enforces `ξ` and preserves strict local order comparisons across all link neighbors. -/
theorem localOrder_preserved_featureZ {L U f : V → ℝ} (g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ)
    (hL : ∀ x, f x - ξ ≤ L x) (hU : ∀ x, U x ≤ f x + ξ) :
    let st := featureZPipeline K (localOrderClassifier K) L U f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, ∀ y ∈ linkVertices K x,
      (f x < f y ↔ st.val x < st.val y) ∧ (f y < f x ↔ st.val y < st.val x)) := by
  obtain ⟨_, _, hlbl, herr, hpl⟩ := featureZPipeline_spec K (localOrderClassifier K) g P hξ hL hU
  exact ⟨herr, hpl, fun x ↦ (localOrderClassifier_label_eq_iff K f _ x).mp (hlbl x)⟩

end LocalOrder

section IsocontoursAndLevelSets

/-- Pointwise lower bound `L_{Φ,f}(x)` for preserving isovalues `a : Fin m → ℝ`. -/
noncomputable def isocontourLowerBound {V : Type*} {m : ℕ} (a : Fin m → ℝ) (f : V → ℝ) (x : V) :
    ℝ := by
  classical exact if ∃ i : Fin m, a i = f x then f x else if h :
    (Finset.univ.filter fun i : Fin m ↦ a i < f x).Nonempty then
    (Finset.univ.filter fun i : Fin m ↦ a i < f x).sup' h a else f x - 1

/-- Pointwise upper bound `U_{Φ,f}(x)` for preserving isovalues `a : Fin m → ℝ`. -/
noncomputable def isocontourUpperBound {V : Type*} {m : ℕ} (a : Fin m → ℝ) (f : V → ℝ) (x : V) :
    ℝ := by
  classical exact if ∃ i : Fin m, a i = f x then f x else if h :
    (Finset.univ.filter fun i : Fin m ↦ f x < a i).Nonempty then
    (Finset.univ.filter fun i : Fin m ↦ f x < a i).inf' h a else f x + 1

/-- Predicate stating that the isocontour `f⁻¹(c)` intersects simplex `σ`. -/
def simplexIntersectsIsocontour {V : Type*} (K : AbstractSimplicialComplex V)
    (f : V → ℝ) (c : ℝ) (σ : Finset V) : Prop :=
  ∃ p : Realization K, p.1.support ⊆ σ ∧ plExtension K f p = c

/-- Definitional equation for `simplexIntersectsIsocontour`. -/
theorem simplexIntersectsIsocontour_def {V : Type*} (K : AbstractSimplicialComplex V) (f : V → ℝ)
    (c : ℝ) (σ : Finset V) : simplexIntersectsIsocontour K f c σ ↔
    ∃ p : Realization K, p.1.support ⊆ σ ∧ plExtension K f p = c := Iff.rfl

/-- Any isovalue `a i < f x` bounds `isocontourLowerBound a f x` from below. -/
theorem le_isocontourLowerBound_of_lt {V : Type*} {m : ℕ} (a : Fin m → ℝ) (f : V → ℝ)
    {x : V} {i : Fin m} (hlt : a i < f x) : a i ≤ isocontourLowerBound a f x := by
  classical dsimp only [isocontourLowerBound]
  by_cases heq : ∃ j : Fin m, a j = f x
  · rw [ite_eq_left heq]; exact hlt.le
  · rw [ite_eq_right heq]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ a j < f x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [dite_eq_left ⟨i, hmem⟩]; exact Finset.le_sup' a hmem

/-- Any isovalue `f x < a i` bounds `isocontourUpperBound a f x` from above. -/
theorem isocontourUpperBound_le_of_lt {V : Type*} {m : ℕ} (a : Fin m → ℝ) (f : V → ℝ)
    {x : V} {i : Fin m} (hlt : f x < a i) : isocontourUpperBound a f x ≤ a i := by
  classical dsimp only [isocontourUpperBound]
  by_cases heq : ∃ j : Fin m, a j = f x
  · rw [ite_eq_left heq]; exact hlt.le
  · rw [ite_eq_right heq]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ f x < a j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [dite_eq_left ⟨i, hmem⟩]; exact Finset.inf'_le a hmem

/-- When `f x = a i`, both `isocontourLowerBound` and `isocontourUpperBound` equal `f x`. -/
theorem isocontourBounds_eq_of_eq {V : Type*} {m : ℕ} (a : Fin m → ℝ) (f : V → ℝ)
    {x : V} {i : Fin m} (heq : f x = a i) :
    isocontourLowerBound a f x = f x ∧ isocontourUpperBound a f x = f x := by
  classical have hex : ∃ j : Fin m, a j = f x := ⟨i, heq.symm⟩
  exact ⟨by dsimp only [isocontourLowerBound]; rw [ite_eq_left hex],
    by dsimp only [isocontourUpperBound]; rw [ite_eq_left hex]⟩

private lemma isocontour_order_iff_of_isInBounds {V : Type*} {m : ℕ} {a : Fin m → ℝ}
    {f f' : V → ℝ} {x : V}
    (hin : IsInBounds (isocontourLowerBound a f) (isocontourUpperBound a f) f f' x) (i : Fin m) :
    (f' x < a i ↔ f x < a i) ∧ (a i < f' x ↔ a i < f x) ∧
      (f' x ≤ a i ↔ f x ≤ a i) ∧ (a i ≤ f' x ↔ a i ≤ f x) := by
  have hlt_of : f x < a i → f' x < a i := fun h ↦ (isInBounds_iff.mp hin).elim
    (fun ⟨_, hU⟩ ↦ lt_of_lt_of_le hU (isocontourUpperBound_le_of_lt a f h)) (· ▸ h)
  have hgt_of : a i < f x → a i < f' x := fun h ↦ (isInBounds_iff.mp hin).elim
    (fun ⟨hL, _⟩ ↦ lt_of_le_of_lt (le_isocontourLowerBound_of_lt a f h) hL) (· ▸ h)
  have heq_of : f x = a i → f' x = a i := fun h ↦
    (isInBounds_tight_eq (isocontourBounds_eq_of_eq a f h).1
      (isocontourBounds_eq_of_eq a f h).2 hin).trans h
  have hlt : f' x < a i ↔ f x < a i := ⟨fun h' ↦ by_contra fun hge ↦
    (not_lt.mp hge).lt_or_eq.elim (fun hgt ↦ lt_asymm h' (hgt_of hgt))
      (fun heq ↦ lt_irrefl _ (heq_of heq.symm ▸ h')), hlt_of⟩
  have hgt : a i < f' x ↔ a i < f x := ⟨fun h' ↦ by_contra fun hle ↦
    (not_lt.mp hle).lt_or_eq.elim (fun hlt ↦ lt_asymm (hlt_of hlt) h')
      (fun heq ↦ lt_irrefl _ (heq_of heq ▸ h')), hgt_of⟩
  exact ⟨hlt, hgt, not_lt.symm.trans ((not_congr hgt).trans not_lt),
    not_lt.symm.trans ((not_congr hlt).trans not_lt)⟩

/-- **Pointwise Isocontour, Sublevel, and Superlevel Preservation**: Whenever every vertex `x` is
in-bounds for `(isocontourLowerBound a f, isocontourUpperBound a f)`, `f'` and `f` preserve all
isocontour simplex intersections, sublevel sets, superlevel sets, and sublevel edge
connectivity. -/
theorem isocontours_preserved_of_isInBounds {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] {m : ℕ} (a : Fin m → ℝ) {f f' : V → ℝ}
    (hin : ∀ x : V, IsInBounds (isocontourLowerBound a f) (isocontourUpperBound a f) f f' x) :
    (∀ i : Fin m, ∀ σ ∈ K,
      simplexIntersectsIsocontour K f' (a i) σ ↔ simplexIntersectsIsocontour K f (a i) σ) ∧
    (∀ i : Fin m, {x : V | f' x ≤ a i} = {x : V | f x ≤ a i}) ∧
    (∀ i : Fin m, {x : V | f' x < a i} = {x : V | f x < a i}) ∧
    (∀ i : Fin m, {x : V | a i ≤ f' x} = {x : V | a i ≤ f x}) ∧
    (∀ i : Fin m, {x : V | a i < f' x} = {x : V | a i < f x}) ∧
    (∀ i : Fin m, ∀ u v : V,
      EdgePathIn K (fun w ↦ f' w ≤ a i) u v ↔ EdgePathIn K (fun w ↦ f w ≤ a i) u v) := by
  have hord := fun i x ↦ isocontour_order_iff_of_isInBounds (hin x) i
  refine ⟨fun i σ hσ ↦ ?_, fun i ↦ Set.ext fun x ↦ (hord i x).2.2.1,
    fun i ↦ Set.ext fun x ↦ (hord i x).1, fun i ↦ Set.ext fun x ↦ (hord i x).2.2.2,
    fun i ↦ Set.ext fun x ↦ (hord i x).2.1, fun i u v ↦ ⟨edgePath_mono K fun w hw ↦
      (hord i w).2.2.1.mp hw, edgePath_mono K fun w hw ↦ (hord i w).2.2.1.mpr hw⟩⟩
  simp only [simplexIntersectsIsocontour_def, exists_mem_simplex_plExtension_eq_iff K _ hσ]
  exact and_congr (exists_congr fun v ↦ and_congr_right fun _ ↦ (hord i v).2.2.1)
    (exists_congr fun w ↦ and_congr_right fun _ ↦ (hord i w).2.2.2)

/-- Trivial star classifier (`label _ _ = 0`, `isBad _ _ _ _ = False`) for bound-only feature
preservation. -/
def trivialStarClassifier {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] : StarClassifier K where
  label _ _ := 0
  isBad _ _ _ _ := False
  correctlyClassified_iff _ _ _ := by simp
  nondegenerate _ _ _ := by rintro ⟨_, _, h⟩; exact False.elim h
  isBad_congr _ _ _ _ _ _ _ := Iff.rfl

private lemma sub_le_tightenLowerBound {V : Type*} (L f : V → ℝ) (ξ : ℝ) (x : V) :
    f x - ξ ≤ tightenLowerBound L f ξ 0 x := by rw [tightenLowerBound_def]; simp

private lemma tightenUpperBound_le_add {V : Type*} (U f : V → ℝ) (ξ : ℝ) (x : V) :
    tightenUpperBound U f ξ 0 x ≤ f x + ξ := by rw [tightenUpperBound_def]; simp

/-- **Isocontour, Sublevel, and Superlevel Preservation via `featureZPipeline`**: Running
`featureZPipeline` with `trivialStarClassifier K` and `ξ`-tightened isocontour bounds enforces `ξ`
while preserving isocontours, sublevel sets, superlevel sets, and sublevel edge connectivity. -/
theorem isocontours_sublevel_superlevel_preserved_featureZ {V : Type*}
    (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]
    {m : ℕ} (a : Fin m → ℝ) (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ) :
    let L := tightenLowerBound (isocontourLowerBound a f) f ξ 0
    let U := tightenUpperBound (isocontourUpperBound a f) f ξ 0
    let st := featureZPipeline K (trivialStarClassifier K) L U f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ i : Fin m, ∀ σ ∈ K,
      simplexIntersectsIsocontour K st.val (a i) σ ↔
        simplexIntersectsIsocontour K f (a i) σ) ∧
    (∀ i : Fin m, {x : V | st.val x ≤ a i} = {x : V | f x ≤ a i}) ∧
    (∀ i : Fin m, {x : V | st.val x < a i} = {x : V | f x < a i}) ∧
    (∀ i : Fin m, {x : V | a i ≤ st.val x} = {x : V | a i ≤ f x}) ∧
    (∀ i : Fin m, {x : V | a i < st.val x} = {x : V | a i < f x}) ∧
    (∀ i : Fin m, ∀ u v : V,
      EdgePathIn K (fun w ↦ st.val w ≤ a i) u v ↔ EdgePathIn K (fun w ↦ f w ≤ a i) u v) := by
  obtain ⟨_, hin_tight, _, herr, hpl⟩ := featureZPipeline_spec K (trivialStarClassifier K) g P hξ
    (sub_le_tightenLowerBound (isocontourLowerBound a f) f ξ)
    (tightenUpperBound_le_add (isocontourUpperBound a f) f ξ)
  exact ⟨herr, hpl, isocontours_preserved_of_isInBounds K a
    fun x ↦ isInBounds_of_isInBounds_tightenBounds (hin_tight x)⟩

end IsocontoursAndLevelSets

section QuantilesAndCombinedFeatures

/-- Pointwise lower bound `L_{Φ,f}(x)` for quantile thresholds `q : Fin k → ℝ`. -/
noncomputable def quantileLowerBound {V : Type*} {k : ℕ} (q : Fin k → ℝ) (f : V → ℝ) (x : V) :
    ℝ := by
  classical exact if h : (Finset.univ.filter fun i : Fin k ↦ q i ≤ f x).Nonempty then
    (Finset.univ.filter fun i : Fin k ↦ q i ≤ f x).sup' h q else f x - 1

/-- Pointwise upper bound `U_{Φ,f}(x)` for quantile thresholds `q : Fin k → ℝ`. -/
noncomputable def quantileUpperBound {V : Type*} {k : ℕ} (q : Fin k → ℝ) (f : V → ℝ) (x : V) :
    ℝ := by
  classical exact if h : (Finset.univ.filter fun i : Fin k ↦ f x < q i).Nonempty then
    (Finset.univ.filter fun i : Fin k ↦ f x < q i).inf' h q else f x + 1

/-- Predicate stating that `s` is an empirical `m`-quantile threshold for `f : V → ℝ`. -/
def IsEmpiricalQuantileThreshold {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (s : ℝ) : Prop :=
  (Finset.univ.filter fun x : V ↦ f x < s).card = m

/-- Definitional equation for `IsEmpiricalQuantileThreshold`. -/
theorem isEmpiricalQuantileThreshold_def {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (s : ℝ) :
    IsEmpiricalQuantileThreshold f m s ↔ (Finset.univ.filter fun x : V ↦ f x < s).card = m :=
  Iff.rfl

/-- Any quantile threshold `q i ≤ f x` bounds `quantileLowerBound q f x` from below. -/
theorem le_quantileLowerBound_of_le {V : Type*} {k : ℕ} (q : Fin k → ℝ) (f : V → ℝ)
    {x : V} {i : Fin k} (hle : q i ≤ f x) : q i ≤ quantileLowerBound q f x := by
  classical dsimp only [quantileLowerBound]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin k ↦ q j ≤ f x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
  rw [dite_eq_left ⟨i, hmem⟩]; exact Finset.le_sup' q hmem

/-- Any quantile threshold `f x < q i` bounds `quantileUpperBound q f x` from above. -/
theorem quantileUpperBound_le_of_lt {V : Type*} {k : ℕ} (q : Fin k → ℝ) (f : V → ℝ)
    {x : V} {i : Fin k} (hlt : f x < q i) : quantileUpperBound q f x ≤ q i := by
  classical dsimp only [quantileUpperBound]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin k ↦ f x < q j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  rw [dite_eq_left ⟨i, hmem⟩]; exact Finset.inf'_le q hmem

/-- **Pointwise Quantile Preservation**: Whenever every vertex `x` is in-bounds for
`(quantileLowerBound q f, quantileUpperBound q f)`, `f'` and `f` have identical `{x | f x < q i}`
and `{x | q i ≤ f x}` sets, empirical counts, and empirical quantile threshold validity. -/
theorem quantiles_preserved_of_isInBounds {V : Type*} [Fintype V] {k : ℕ} (q : Fin k → ℝ)
    {f f' : V → ℝ}
    (hin : ∀ x : V, IsInBounds (quantileLowerBound q f) (quantileUpperBound q f) f f' x) :
    (∀ i : Fin k, {x : V | f' x < q i} = {x : V | f x < q i}) ∧
    (∀ i : Fin k, {x : V | q i ≤ f' x} = {x : V | q i ≤ f x}) ∧
    (∀ i : Fin k, (Finset.univ.filter fun x : V ↦ f' x < q i).card =
      (Finset.univ.filter fun x : V ↦ f x < q i).card) ∧
    (∀ i : Fin k, (Finset.univ.filter fun x : V ↦ q i ≤ f' x).card =
      (Finset.univ.filter fun x : V ↦ q i ≤ f x).card) ∧
    (∀ i : Fin k, ∀ m : ℕ,
      IsEmpiricalQuantileThreshold f' m (q i) ↔ IsEmpiricalQuantileThreshold f m (q i)) := by
  have hlt_iff : ∀ i : Fin k, ∀ x : V, f' x < q i ↔ f x < q i := fun i x ↦ ⟨fun h' ↦ by_contra
    fun hge ↦ (isInBounds_iff.mp (hin x)).elim (fun ⟨hL, _⟩ ↦ absurd (lt_of_le_of_lt
      (le_quantileLowerBound_of_le q f (not_lt.mp hge)) hL) (not_lt_of_gt h'))
      (fun heq ↦ absurd (heq ▸ not_lt.mp hge) (not_le_of_gt h')), fun h ↦
    (isInBounds_iff.mp (hin x)).elim (fun ⟨_, hU⟩ ↦
      lt_of_lt_of_le hU (quantileUpperBound_le_of_lt q f h)) (· ▸ h)⟩
  have hge_iff : ∀ i : Fin k, ∀ x : V, q i ≤ f' x ↔ q i ≤ f x :=
    fun i x ↦ not_lt.symm.trans ((not_congr (hlt_iff i x)).trans not_lt)
  have hcard_lt : ∀ i : Fin k, (Finset.univ.filter fun x : V ↦ f' x < q i).card =
      (Finset.univ.filter fun x : V ↦ f x < q i).card :=
    fun i ↦ congrArg Finset.card (Finset.filter_congr fun x _ ↦ hlt_iff i x)
  exact ⟨fun i ↦ Set.ext (hlt_iff i), fun i ↦ Set.ext (hge_iff i), hcard_lt,
    fun i ↦ congrArg Finset.card (Finset.filter_congr fun x _ ↦ hge_iff i x),
    fun i m ↦ by simp only [isEmpiricalQuantileThreshold_def, hcard_lt i]⟩

/-- **Quantile Preservation via `featureZPipeline`**: Running `featureZPipeline` with
`trivialStarClassifier K` and `ξ`-tightened quantile bounds enforces `ξ` while preserving
`{x | f x < q i}`, `{x | q i ≤ f x}`, empirical counts, and empirical quantile thresholds. -/
theorem quantiles_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]
    [Fintype V] {k : ℕ} (q : Fin k → ℝ) (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ) :
    let L := tightenLowerBound (quantileLowerBound q f) f ξ 0
    let U := tightenUpperBound (quantileUpperBound q f) f ξ 0
    let st := featureZPipeline K (trivialStarClassifier K) L U f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ i : Fin k, {x : V | st.val x < q i} = {x : V | f x < q i}) ∧
    (∀ i : Fin k, {x : V | q i ≤ st.val x} = {x : V | q i ≤ f x}) ∧
    (∀ i : Fin k, (Finset.univ.filter fun x : V ↦ st.val x < q i).card =
      (Finset.univ.filter fun x : V ↦ f x < q i).card) ∧
    (∀ i : Fin k, (Finset.univ.filter fun x : V ↦ q i ≤ st.val x).card =
      (Finset.univ.filter fun x : V ↦ q i ≤ f x).card) ∧
    (∀ i : Fin k, ∀ m : ℕ,
      IsEmpiricalQuantileThreshold st.val m (q i) ↔ IsEmpiricalQuantileThreshold f m (q i)) := by
  obtain ⟨_, hin_tight, _, herr, hpl⟩ := featureZPipeline_spec K (trivialStarClassifier K) g P hξ
    (sub_le_tightenLowerBound (quantileLowerBound q f) f ξ)
    (tightenUpperBound_le_add (quantileUpperBound q f) f ξ)
  exact ⟨herr, hpl, quantiles_preserved_of_isInBounds q
    fun x ↦ isInBounds_of_isInBounds_tightenBounds (hin_tight x)⟩

/-- Iterated `combineLowerBound` over `L : Fin m → V → ℝ` with baseline `L₀`. -/
def finLowerBound {V : Type*} (L₀ : V → ℝ) : ∀ {m : ℕ}, (Fin m → V → ℝ) → V → ℝ
  | 0, _ => L₀
  | _ + 1, L => combineLowerBound (L 0) (finLowerBound L₀ (fun i ↦ L i.succ))

/-- Iterated `combineUpperBound` over `U : Fin m → V → ℝ` with baseline `U₀`. -/
def finUpperBound {V : Type*} (U₀ : V → ℝ) : ∀ {m : ℕ}, (Fin m → V → ℝ) → V → ℝ
  | 0, _ => U₀
  | _ + 1, U => combineUpperBound (U 0) (finUpperBound U₀ (fun i ↦ U i.succ))

/-- `L₀ x ≤ finLowerBound L₀ L x` for every `x` and family `L`. -/
theorem base_le_finLowerBound {V : Type*} (L₀ : V → ℝ) {m : ℕ} (L : Fin m → V → ℝ) (x : V) :
    L₀ x ≤ finLowerBound L₀ L x :=
  Nat.rec (fun _ ↦ le_rfl) (fun _ ih _ ↦ le_max_of_le_right (ih _)) m L

/-- `finUpperBound U₀ U x ≤ U₀ x` for every `x` and family `U`. -/
theorem finUpperBound_le_base {V : Type*} (U₀ : V → ℝ) {m : ℕ} (U : Fin m → V → ℝ) (x : V) :
    finUpperBound U₀ U x ≤ U₀ x :=
  Nat.rec (fun _ ↦ le_rfl) (fun _ ih _ ↦ min_le_of_right_le (ih _)) m U

/-- Being in-bounds for `(finLowerBound L₀ L, finUpperBound U₀ U)` is equivalent to being in-bounds
for `(L₀, U₀)` and simultaneously for every `(L i, U i)`. -/
@[grind =] theorem isInBounds_finBounds_iff {V : Type*} {L₀ U₀ : V → ℝ} {m : ℕ}
    (L U : Fin m → V → ℝ) (f f' : V → ℝ) (x : V) :
    IsInBounds (finLowerBound L₀ L) (finUpperBound U₀ U) f f' x ↔
      IsInBounds L₀ U₀ f f' x ∧ ∀ i : Fin m, IsInBounds (L i) (U i) f f' x := by
  induction m with | zero => simp [finLowerBound, finUpperBound] | succ m ih =>
    simp only [finLowerBound, finUpperBound, isInBounds_combineBounds_iff, ih, Fin.forall_fin_succ]
    tauto

/-- **Simultaneous Multi-Feature Preservation**: Given any finite family of feature bounds
`(L i, U i)` (`i : Fin m`) and star classifiers `C j` (`j : Fin k`), running `featureZPipeline`
with `finLowerBound`, `finUpperBound`, and `finStarClassifier` enforces `ξ` while preserving all
pointwise feature bounds and all star classifier labels. -/
theorem combinedFeatures_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {m k : ℕ} (L U : Fin m → V → ℝ) (C : Fin k → StarClassifier K)
    (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ) :
    let Lcomb := finLowerBound (fun x ↦ f x - ξ) L
    let Ucomb := finUpperBound (fun x ↦ f x + ξ) U
    let st := featureZPipeline K (finStarClassifier C) Lcomb Ucomb f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ i : Fin m, ∀ x : V, IsInBounds (L i) (U i) f st.val x) ∧
    (∀ j : Fin k, ∀ x : V, (C j).label f x = (C j).label st.val x) := by
  obtain ⟨_, hin, hlbl, herr, hpl⟩ := featureZPipeline_spec K (finStarClassifier C) g P hξ
    (base_le_finLowerBound (fun y ↦ f y - ξ) L) (finUpperBound_le_base (fun y ↦ f y + ξ) U)
  exact ⟨herr, hpl, fun i x ↦ ((isInBounds_finBounds_iff L U f _ x).mp (hin x)).2 i,
    fun j x ↦ (finStarClassifier_label_eq_iff C f _ x).mp (hlbl x) j⟩

/-- **Binary Feature Composition Preservation**: Combining two feature specifications
`(L₁, U₁, C₁)` and `(L₂, U₂, C₂)` via `combineLowerBound`, `combineUpperBound`, and
`combineStarClassifier` preserves both feature bounds and both star classifiers simultaneously. -/
theorem combineTwoFeatures_preserved_featureZ {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] (L₁ U₁ L₂ U₂ : V → ℝ) (C₁ C₂ : StarClassifier K)
    (f g : V → ℝ) {ξ : ℝ} (P : ℕ) (hξ : 0 ≤ ξ) :
    let Lcomb := tightenLowerBound (combineLowerBound L₁ L₂) f ξ 0
    let Ucomb := tightenUpperBound (combineUpperBound U₁ U₂) f ξ 0
    let st := featureZPipeline K (combineStarClassifier C₁ C₂) Lcomb Ucomb f g ξ P
    (∀ x : V, |st.val x - f x| ≤ ξ) ∧
    (∀ p : Realization K, |plExtension K st.val p - plExtension K f p| ≤ ξ) ∧
    (∀ x : V, IsInBounds L₁ U₁ f st.val x) ∧ (∀ x : V, IsInBounds L₂ U₂ f st.val x) ∧
    (∀ x : V, C₁.label f x = C₁.label st.val x) ∧
    (∀ x : V, C₂.label f x = C₂.label st.val x) := by
  obtain ⟨_, hin, hlbl, herr, hpl⟩ := featureZPipeline_spec K (combineStarClassifier C₁ C₂) g P hξ
    (sub_le_tightenLowerBound (combineLowerBound L₁ L₂) f ξ)
    (tightenUpperBound_le_add (combineUpperBound U₁ U₂) f ξ)
  have h12 : ∀ x : V, (IsInBounds L₁ U₁ f _ x ∧ IsInBounds L₂ U₂ f _ x) ∧
      (C₁.label f x = C₁.label _ x ∧ C₂.label f x = C₂.label _ x) := fun x ↦ by
    have hx : ((Nat.pair (Equiv.intEquivNat (C₁.label f x)) (Equiv.intEquivNat (C₂.label f x)) :
      ℕ) : ℤ) = ((Nat.pair (Equiv.intEquivNat (C₁.label _ x))
      (Equiv.intEquivNat (C₂.label _ x)) : ℕ) : ℤ) := hlbl x
    simp only [Nat.cast_inj, Nat.pair_eq_pair, Equiv.apply_eq_iff_eq] at hx
    exact ⟨isInBounds_combineBounds_iff.mp (isInBounds_of_isInBounds_tightenBounds (hin x)), hx⟩
  exact ⟨herr, hpl, fun x ↦ (h12 x).1.1, fun x ↦ (h12 x).1.2,
    fun x ↦ (h12 x).2.1, fun x ↦ (h12 x).2.2⟩
end QuantilesAndCombinedFeatures
end Papers.arxiv_2610_12371
