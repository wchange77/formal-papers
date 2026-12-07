module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Fatime Rasiti, Patrick
   Schnider, "Computing Enclosing Depth", arXiv:2402.12371, https://arxiv.org/abs/2402.12371.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Topology.Dimension.GeneralPosition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Core Definitions for "Computing Enclosing Depth" (`arXiv:2402.12371`)

This module defines the fundamental objects from Section 1 (`main.tex:79-103`) and Section 3
(`main.tex:197-226`) of Bernd Gärtner, Fatime Rasiti, and Patrick Schnider,
*"Computing Enclosing Depth"* (`arXiv:2402.12371`), together with their semantic API:

## Main definitions

- `Papers.arxiv_2402_12371.DepthMeasure`: Definition 1 (`main.tex:79-81`), a depth measure on
  finite point sets in `ℝ^d`.
- `Papers.arxiv_2402_12371.Encloses`: pairwise disjoint subsets `S₁, …, S_{d+1}` enclosing `q`.
- `Papers.arxiv_2402_12371.KEncloses`, `Papers.arxiv_2402_12371.SetKEncloses`: Definition 2
  (`main.tex:92-99`), `k`-enclosing tuples and point sets of size `(d + 1) * k`.
- `Papers.arxiv_2402_12371.enclosingDepth`, `Papers.arxiv_2402_12371.enclosingDepthMeasure`:
  Definition 3 (`main.tex:101-103`), the enclosing depth `ED(S, q)`.
- `Papers.arxiv_2402_12371.InGeneralPositionSet`: set-level affine general position via
  `EuclideanSpace.InGeneralPosition` (every subset of size `≤ d + 1` is affinely independent).
- `Papers.arxiv_2402_12371.ClosedHalfspace`: closed halfspace `{x | 0 ≤ ⟪normal, x - q⟫_ℝ}`
  in `ℝ^d` containing `q` on its boundary, with `carrier`, `boundary`, `openCarrier`, `opposite`,
  `HalfspacesInGeneralPosition`, and `BoundaryContainsPoints`.

## Main results

- `le_enclosingDepth_iff`, `enclosingDepth_eq_iff`, `enclosingDepth_image_add`: exact
  characterization and translation invariance of enclosing depth.
- `ClosedHalfspace.closure_compl_carrier_eq_opposite`,
  `ClosedHalfspace.frontier_carrier_eq_boundary`: topological boundary and complement closure of
  `ClosedHalfspace`.
- `halfspacesInGeneralPosition_iff_finrank_iInter_boundary`: equivalence of linear independence of
  up to `d` normals with `(d - k)`-dimensional boundary hyperplane intersections (`main.tex:213`).
- `mem_convexHull_pos_weights_of_inGeneralPosition`: strictly positive barycentric weights for
  simplices enclosing `q` in general position.
-/

public section

namespace Papers.arxiv_2402_12371

open Function
open scoped BigOperators RealInnerProductSpace

/-- **Definition 1 (Depth measure, `main.tex:79-81`)**: A depth measure in `ℝ^d` assigns to every
finite point set `S ⊆ ℝ^d` and query point `q ∈ ℝ^d` a nonnegative real depth value. -/
abbrev DepthMeasure (d : ℕ) : Type :=
  Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → NNReal

section EnclosingDepth

variable {d : ℕ}

/-- A family `P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))` *encloses* a query point `q` if
the sets `P i` are pairwise disjoint and for every transversal `p i ∈ P i`, the point `q` lies in
the convex hull of `{p 0, …, p d}`. -/
def Encloses (P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  Pairwise (Disjoint on P) ∧
    ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, p i ∈ P i) → q ∈ convexHull ℝ (Set.range p)

/-- Characterization of `Encloses` via pairwise disjointness and transversals. -/
theorem encloses_iff {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    Encloses P q ↔
      Pairwise (Disjoint on P) ∧
        ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
          (∀ i, p i ∈ P i) → q ∈ convexHull ℝ (Set.range p) :=
  Iff.rfl

/-- Pairwise disjointness extracted from `Encloses`. -/
theorem Encloses.pairwise_disjoint {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} (h : Encloses P q) : Pairwise (Disjoint on P) :=
  h.1

/-- Transversal convex-hull containment extracted from `Encloses`. -/
theorem Encloses.mem_convexHull {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} (h : Encloses P q)
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ P i) :
    q ∈ convexHull ℝ (Set.range p) :=
  h.2 p hp

/-- Shrinking each part of an enclosing family preserves enclosingness. -/
theorem Encloses.mono {P Q : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} (hQ : Encloses Q q) (hsub : ∀ i, P i ⊆ Q i) :
    Encloses P q := by
  refine ⟨fun i j hij ↦ (hQ.1 hij).mono (hsub i) (hsub j), fun p hp ↦ ?_⟩
  exact hQ.2 p fun i ↦ hsub i (hp i)

/-- **Definition 2 (`k`-enclosing tuple, `main.tex:92-99`)**: `P` `k`-encloses `q` if `P` encloses
`q` and every `P i` has cardinality `k`. -/
def KEncloses (k : ℕ) (P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  Encloses P q ∧ ∀ i, (P i).card = k

/-- Characterization of `KEncloses`. -/
theorem kEncloses_iff {k : ℕ} {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    KEncloses k P q ↔ Encloses P q ∧ ∀ i, (P i).card = k :=
  Iff.rfl

/-- **Definition 2 (`k`-enclosing set, `main.tex:92-99`)**: A point set `S` of size `(d + 1) * k`
`k`-encloses `q` if it partitions into `d + 1` pairwise disjoint subsets of size `k` that
`k`-enclose `q`. -/
def SetKEncloses (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  S.card = (d + 1) * k ∧
    ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      Finset.univ.biUnion P = S ∧ KEncloses k P q

/-- Characterization of `SetKEncloses`. -/
theorem setKEncloses_iff {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    SetKEncloses k S q ↔
      S.card = (d + 1) * k ∧
        ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
          Finset.univ.biUnion P = S ∧ KEncloses k P q :=
  Iff.rfl

/-- The empty tuple `0`-encloses any query point `q`. -/
theorem kEncloses_zero (q : EuclideanSpace ℝ (Fin d)) :
    KEncloses 0 (fun _ : Fin (d + 1) ↦ (∅ : Finset (EuclideanSpace ℝ (Fin d)))) q := by
  refine ⟨⟨fun _ _ _ ↦ Finset.disjoint_empty_left _, fun p hp ↦ ?_⟩, fun _ ↦ rfl⟩
  exact False.elim (Finset.notMem_empty (p 0) (hp 0))

/-- Any `k`-enclosing family inside `S` satisfies `(d + 1) * k ≤ S.card`. -/
theorem KEncloses.mul_le_card {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ i, P i ⊆ S) (hP : KEncloses k P q) : (d + 1) * k ≤ S.card := by
  have hbi : Finset.univ.biUnion P ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hsub i hxi
  have hcard : (Finset.univ.biUnion P).card = (d + 1) * k := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hP.1.1 hij)]
    simp [hP.2]
  calc
    (d + 1) * k = (Finset.univ.biUnion P).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hbi

/-- Equivalence between finding `k`-enclosing subsets of `S` and finding a `k`-enclosing subset
`S' ⊆ S` of size `(d + 1) * k`. -/
theorem exists_kEncloses_iff_exists_setKEncloses {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)} :
    (∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, P i ⊆ S) ∧ KEncloses k P q) ↔
      ∃ S' ⊆ S, SetKEncloses k S' q := by
  constructor
  · rintro ⟨P, hsub, hP⟩
    refine ⟨Finset.univ.biUnion P, ?_, ?_, P, rfl, hP⟩
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      exact hsub i hxi
    · rw [Finset.card_biUnion (fun i _ j _ hij ↦ hP.1.1 hij)]
      simp [hP.2]
  · rintro ⟨S', hS'S, _, P, hbi, hP⟩
    refine ⟨P, fun i x hx ↦ hS'S ?_, hP⟩
    rw [← hbi]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

/-- Monotonicity of `k`-enclosing existence in `k`: if `k' ≤ k`, any `k`-enclosing family inside
`S` yields a `k'`-enclosing family inside `S`. -/
theorem exists_kEncloses_of_le {k' k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} (hle : k' ≤ k)
    (h : ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ i, P i ⊆ S) ∧ KEncloses k P q) :
    ∃ P' : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ i, P' i ⊆ S) ∧ KEncloses k' P' q := by
  rcases h with ⟨P, hsub, hP⟩
  have hex : ∀ i, ∃ Q ⊆ P i, Q.card = k' := fun i ↦
    Finset.exists_subset_card_eq (by rw [hP.2 i]; exact hle)
  choose P' hP'sub hP'card using hex
  exact ⟨P', fun i ↦ (hP'sub i).trans (hsub i), ⟨hP.1.mono hP'sub, hP'card⟩⟩

/-- **Definition 3 (Enclosing Depth, `main.tex:101-103`)**: The enclosing depth `ED(S, q)` is the
maximum `k` for which there exist subsets `S₁, …, S_{d+1} ⊆ S` that `k`-enclose `q`. -/
noncomputable def enclosingDepth (S : Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun k ↦ ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ i, P i ⊆ S) ∧ KEncloses k P q) S.card

/-- Enclosing depth packaged as a `DepthMeasure d`. -/
noncomputable def enclosingDepthMeasure (d : ℕ) : DepthMeasure d :=
  fun S q ↦ (enclosingDepth S q : NNReal)

/-- Characterization of lower bounds on `enclosingDepth S q`. -/
theorem le_enclosingDepth_iff {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    k ≤ enclosingDepth S q ↔
      ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, P i ⊆ S) ∧ KEncloses k P q := by
  classical
  constructor
  · intro hk
    have hspec :
        ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
          (∀ i, P i ⊆ S) ∧ KEncloses (enclosingDepth S q) P q := by
      unfold enclosingDepth
      have h0 : ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
          (∀ i, P i ⊆ S) ∧ KEncloses 0 P q :=
        ⟨fun _ ↦ ∅, fun _ ↦ Finset.empty_subset _, kEncloses_zero q⟩
      exact Nat.findGreatest_spec
        (P := fun k ↦ ∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
          (∀ i, P i ⊆ S) ∧ KEncloses k P q)
        (m := 0) (Nat.zero_le S.card) h0
    exact exists_kEncloses_of_le hk hspec
  · intro h
    rcases h with ⟨P, hsub, hP⟩
    have hk_le : k ≤ S.card := by
      have hm := hP.mul_le_card hsub
      exact le_trans (Nat.le_mul_of_pos_left k (Nat.succ_pos d)) hm
    unfold enclosingDepth
    exact Nat.le_findGreatest hk_le ⟨P, hsub, hP⟩

/-- Characterization of upper bounds on `enclosingDepth S q`. -/
theorem enclosingDepth_le_iff {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    enclosingDepth S q ≤ k ↔
      ∀ m, (∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, P i ⊆ S) ∧ KEncloses m P q) → m ≤ k := by
  constructor
  · intro hle m hm
    exact le_trans (le_enclosingDepth_iff.mpr hm) hle
  · intro h
    exact h (enclosingDepth S q) (le_enclosingDepth_iff.mp le_rfl)

/-- Exact characterization of `enclosingDepth S q = k`. -/
theorem enclosingDepth_eq_iff {k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d)} :
    enclosingDepth S q = k ↔
      (∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, P i ⊆ S) ∧ KEncloses k P q) ∧
      ∀ m, (∃ P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, P i ⊆ S) ∧ KEncloses m P q) → m ≤ k := by
  rw [le_antisymm_iff, enclosingDepth_le_iff, le_enclosingDepth_iff, and_comm]

/-- Cardinality bound `(d + 1) * enclosingDepth S q ≤ S.card`. -/
theorem mul_enclosingDepth_le_card (S : Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    (d + 1) * enclosingDepth S q ≤ S.card := by
  rcases le_enclosingDepth_iff.mp le_rfl with ⟨P, hsub, hP⟩
  exact hP.mul_le_card hsub

/-- Monotonicity of `enclosingDepth` in the point set `S`. -/
@[gcongr]
theorem enclosingDepth_mono {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) (q : EuclideanSpace ℝ (Fin d)) :
    enclosingDepth S₁ q ≤ enclosingDepth S₂ q := by
  rw [le_enclosingDepth_iff]
  rcases le_enclosingDepth_iff.mp le_rfl with ⟨P, hPS₁, hP⟩
  exact ⟨P, fun i ↦ (hPS₁ i).trans hsub, hP⟩

/-- Translation preserves `Encloses`. -/
theorem encloses_image_add_iff {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    {q v : EuclideanSpace ℝ (Fin d)} :
    Encloses (fun i ↦ (P i).image (· + v)) (q + v) ↔ Encloses P q := by
  classical
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v) :=
    add_left_injective v
  have hfun : (⇑(AffineEquiv.vaddConst ℝ v).toAffineMap :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (· + v) := by
    funext x; simp [AffineEquiv.vaddConst_apply, add_comm]
  constructor
  · rintro ⟨hdisj, htrans⟩
    refine ⟨fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
    · change Disjoint (P i) (P j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Finset.disjoint_left.mp (hdisj hij)
        (Finset.mem_image_of_mem _ hxi) (Finset.mem_image_of_mem _ hxj)
    · have hmem := htrans (fun i ↦ p i + v) (fun i ↦ Finset.mem_image_of_mem _ (hp i))
      have hconv :
          (fun x ↦ x + v) '' convexHull ℝ (Set.range p) =
            convexHull ℝ (Set.range (fun i ↦ p i + v)) := by
        have h1 := (AffineEquiv.vaddConst ℝ v).toAffineMap.image_convexHull (Set.range p)
        rw [hfun, ← Set.range_comp] at h1
        exact h1
      rw [← hconv] at hmem
      rcases hmem with ⟨x, hx, hxv⟩
      exact hinj hxv ▸ hx
  · rintro ⟨hdisj, htrans⟩
    refine ⟨fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
    · change Disjoint ((P i).image (· + v)) ((P j).image (· + v))
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxj with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp (hdisj hij) ha (hinj hba ▸ hb)
    · have hpre : ∀ i, ∃ a ∈ P i, a + v = p i := fun i ↦ Finset.mem_image.mp (hp i)
      choose a ha hap using hpre
      have hmem := htrans a ha
      have hconv :
          (fun x ↦ x + v) '' convexHull ℝ (Set.range a) =
            convexHull ℝ (Set.range p) := by
        have h1 := (AffineEquiv.vaddConst ℝ v).toAffineMap.image_convexHull (Set.range a)
        rw [hfun] at h1
        have hr : (fun x ↦ x + v) '' Set.range a = Set.range p := by
          rw [← Set.range_comp]
          congr 1; funext i; exact hap i
        rw [hr] at h1
        exact h1
      rw [← hconv]
      exact ⟨q, hmem, rfl⟩

/-- Translation invariance of `enclosingDepth`. -/
theorem enclosingDepth_image_add (S : Finset (EuclideanSpace ℝ (Fin d)))
    (q v : EuclideanSpace ℝ (Fin d)) :
    enclosingDepth (S.image (· + v)) (q + v) = enclosingDepth S q := by
  classical
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ x + v) :=
    add_left_injective v
  apply le_antisymm
  · rw [enclosingDepth_le_iff]
    rintro m ⟨P, hsub, hP⟩
    rw [le_enclosingDepth_iff]
    refine ⟨fun i ↦ (P i).image (· + (-v)), ?_, ?_⟩
    · intro i x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hsub i hy) with ⟨z, hz, rfl⟩
      simpa using hz
    · have hrew : (fun i ↦ ((P i).image (· + (-v))).image (· + v)) = P := by
        funext i; ext x
        simp only [Finset.mem_image, exists_exists_and_eq_and, neg_add_cancel_right,
          exists_eq_right]
      have h1 : Encloses (fun i ↦ (P i).image (· + (-v))) q := by
        have h2 := encloses_image_add_iff (P := fun i ↦ (P i).image (· + (-v))) (q := q) (v := v)
        rw [hrew] at h2
        exact h2.mp hP.1
      refine ⟨h1, fun i ↦ ?_⟩
      rw [Finset.card_image_of_injective _ (add_left_injective (-v)), hP.2 i]
  · rw [enclosingDepth_le_iff]
    rintro m ⟨P, hsub, hP⟩
    rw [le_enclosingDepth_iff]
    refine ⟨fun i ↦ (P i).image (· + v), fun i ↦ Finset.image_subset_image (hsub i), ?_, ?_⟩
    · exact encloses_image_add_iff.mpr hP.1
    · intro i
      rw [Finset.card_image_of_injective _ hinj, hP.2 i]

/-- Translating `S` by `-q` preserves `enclosingDepth` and moves the query point to `0`. -/
theorem enclosingDepth_image_sub (S : Finset (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    enclosingDepth (S.image (· - q)) 0 = enclosingDepth S q := by
  have h := enclosingDepth_image_add S q (-q)
  simpa [sub_eq_add_neg] using h

end EnclosingDepth

section Halfspaces

variable {d : ℕ}

/-- A closed halfspace in `ℝ^d` containing a point `q` on its bounding hyperplane, represented by a
nonzero inward normal vector `normal ≠ 0`. Its point set is `{x | 0 ≤ ⟪normal, x - q⟫_ℝ}`. -/
@[ext]
structure ClosedHalfspace (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) where
  /-- Nonzero inward normal vector of the halfspace. -/
  normal : EuclideanSpace ℝ (Fin d)
  /-- Nondegeneracy: the normal vector is nonzero. -/
  normal_ne_zero : normal ≠ 0

namespace ClosedHalfspace

variable {q : EuclideanSpace ℝ (Fin d)}

/-- The closed point set `{x ∈ ℝ^d | 0 ≤ ⟪H.normal, x - q⟫_ℝ}` of a halfspace `H`. -/
def carrier (H : ClosedHalfspace d q) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ inner ℝ H.normal (x - q)}

/-- The bounding hyperplane `{x ∈ ℝ^d | ⟪H.normal, x - q⟫_ℝ = 0}` of `H`. -/
def boundary (H : ClosedHalfspace d q) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | inner ℝ H.normal (x - q) = 0}

/-- The open halfspace `{x ∈ ℝ^d | 0 < ⟪H.normal, x - q⟫_ℝ}` of `H`. -/
def openCarrier (H : ClosedHalfspace d q) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < inner ℝ H.normal (x - q)}

/-- The opposite closed halfspace `{x ∈ ℝ^d | ⟪H.normal, x - q⟫_ℝ ≤ 0}`, equal to the closure of
the complement of `H.carrier`. -/
def opposite (H : ClosedHalfspace d q) : ClosedHalfspace d q where
  normal := -H.normal
  normal_ne_zero := neg_ne_zero.mpr H.normal_ne_zero

/-- The bounding hyperplane of `H` viewed as an `AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def boundaryAffineSubspace (H : ClosedHalfspace d q) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' q (LinearMap.ker (innerSL ℝ H.normal).toLinearMap)

@[simp]
theorem mem_carrier_iff (H : ClosedHalfspace d q) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.carrier ↔ 0 ≤ inner ℝ H.normal (x - q) :=
  Iff.rfl

@[simp]
theorem mem_boundary_iff (H : ClosedHalfspace d q) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.boundary ↔ inner ℝ H.normal (x - q) = 0 :=
  Iff.rfl

@[simp]
theorem mem_openCarrier_iff (H : ClosedHalfspace d q) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.openCarrier ↔ 0 < inner ℝ H.normal (x - q) :=
  Iff.rfl

@[simp]
theorem opposite_normal (H : ClosedHalfspace d q) : H.opposite.normal = -H.normal := by
  rfl

@[simp]
theorem opposite_opposite (H : ClosedHalfspace d q) : H.opposite.opposite = H := by
  ext; simp [opposite]

theorem mem_opposite_carrier_iff (H : ClosedHalfspace d q) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ H.opposite.carrier ↔ inner ℝ H.normal (x - q) ≤ 0 := by
  simp [carrier, opposite, inner_neg_left]

@[simp]
theorem opposite_boundary (H : ClosedHalfspace d q) : H.opposite.boundary = H.boundary := by
  ext x
  simp [boundary, opposite, inner_neg_left]

theorem self_mem_boundary (H : ClosedHalfspace d q) : q ∈ H.boundary := by
  simp [boundary]

theorem self_mem_carrier (H : ClosedHalfspace d q) : q ∈ H.carrier := by
  simp [carrier]

theorem boundary_subset_carrier (H : ClosedHalfspace d q) : H.boundary ⊆ H.carrier := by
  intro _ hx
  exact le_of_eq ((mem_boundary_iff H).mp hx).symm

theorem openCarrier_subset_carrier (H : ClosedHalfspace d q) : H.openCarrier ⊆ H.carrier := by
  intro _ hx
  exact le_of_lt ((mem_openCarrier_iff H).mp hx)

theorem coe_boundaryAffineSubspace (H : ClosedHalfspace d q) :
    (H.boundaryAffineSubspace : Set (EuclideanSpace ℝ (Fin d))) = H.boundary := by
  ext x
  simp [boundaryAffineSubspace, boundary, AffineSubspace.mem_mk', vsub_eq_sub]

theorem isClosed_carrier (H : ClosedHalfspace d q) : IsClosed H.carrier := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ H.normal (x - q)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_le continuous_const hcont

theorem isOpen_openCarrier (H : ClosedHalfspace d q) : IsOpen H.openCarrier := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ H.normal (x - q)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isOpen_lt continuous_const hcont

theorem convex_carrier (H : ClosedHalfspace d q) : Convex ℝ H.carrier := by
  intro x hx y hy a b ha hb hab
  simp only [mem_carrier_iff] at hx hy ⊢
  have hsub : a • x + b • y - q = a • (x - q) + b • (y - q) := by
    calc
      a • x + b • y - q = a • x + b • y - (a + b) • q := by rw [hab, one_smul]
      _ = a • (x - q) + b • (y - q) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- The closure of the complement of `H.carrier` equals `H.opposite.carrier` (`main.tex:224`). -/
theorem closure_compl_carrier_eq_opposite (H : ClosedHalfspace d q) :
    closure H.carrierᶜ = H.opposite.carrier := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ H.opposite.isClosed_carrier
    intro x hx
    simp only [Set.mem_compl_iff, mem_carrier_iff, not_le] at hx
    exact (mem_opposite_carrier_iff H).mpr (le_of_lt hx)
  · intro x hx
    rw [mem_opposite_carrier_iff] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hnorm_pos : 0 < ‖H.normal‖ := norm_pos_iff.mpr H.normal_ne_zero
    let t : ℝ := ε / (2 * ‖H.normal‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hnorm_pos)
    refine ⟨x - t • H.normal, ?_, ?_⟩
    · simp only [Set.mem_compl_iff, mem_carrier_iff, not_le]
      have hcalc : inner ℝ H.normal (x - t • H.normal - q) =
          inner ℝ H.normal (x - q) - t * ‖H.normal‖ ^ 2 := by
        rw [show x - t • H.normal - q = (x - q) - t • H.normal by abel,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hcalc]
      have hpos : 0 < t * ‖H.normal‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
      linarith
    · rw [dist_eq_norm, show x - (x - t • H.normal) = t • H.normal by abel,
        norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have : t * ‖H.normal‖ = ε / 2 := by
        dsimp [t]
        field_simp [hnorm_pos.ne']
      linarith

/-- The topological frontier of `H.carrier` is `H.boundary`. -/
theorem frontier_carrier_eq_boundary (H : ClosedHalfspace d q) :
    frontier H.carrier = H.boundary := by
  rw [frontier_eq_closure_inter_closure, H.isClosed_carrier.closure_eq,
    H.closure_compl_carrier_eq_opposite]
  ext x
  rw [Set.mem_inter_iff, H.mem_carrier_iff, H.mem_opposite_carrier_iff, H.mem_boundary_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩

/-- Scaling the inward normal by a positive real preserves the halfspace carrier. -/
theorem carrier_smul_pos (H : ClosedHalfspace d q) {c : ℝ} (hc : 0 < c) :
    (⟨c • H.normal, smul_ne_zero hc.ne' H.normal_ne_zero⟩ : ClosedHalfspace d q).carrier =
      H.carrier := by
  ext x
  simp only [mem_carrier_iff, inner_smul_left, RCLike.conj_to_real]
  exact mul_nonneg_iff_of_pos_left hc

end ClosedHalfspace

/-- `d + 1` closed halfspaces in `ℝ^d` through `q` are in *general position* (`main.tex:213`) if
any `k ≤ d` of their normal vectors are linearly independent (equivalently, any `k ≤ d` of their
bounding hyperplanes intersect in a `(d - k)`-dimensional affine subspace). -/
def HalfspacesInGeneralPosition {q : EuclideanSpace ℝ (Fin d)}
    (H : Fin (d + 1) → ClosedHalfspace d q) : Prop :=
  ∀ s : Finset (Fin (d + 1)), s.card ≤ d →
    LinearIndependent ℝ (fun i : s ↦ (H i.1).normal)

/-- Characterization of `HalfspacesInGeneralPosition`. -/
theorem halfspacesInGeneralPosition_iff {q : EuclideanSpace ℝ (Fin d)}
    {H : Fin (d + 1) → ClosedHalfspace d q} :
    HalfspacesInGeneralPosition H ↔
      ∀ s : Finset (Fin (d + 1)), s.card ≤ d →
        LinearIndependent ℝ (fun i : s ↦ (H i.1).normal) :=
  Iff.rfl

/-- Equivalent affine-dimension characterization of `HalfspacesInGeneralPosition`
(`main.tex:213`): for any `k ≤ d` halfspaces, the intersection of their bounding hyperplanes has
direction of dimension `d - k`. -/
theorem halfspacesInGeneralPosition_iff_finrank_iInter_boundary
    {q : EuclideanSpace ℝ (Fin d)} (H : Fin (d + 1) → ClosedHalfspace d q) :
    HalfspacesInGeneralPosition H ↔
      ∀ s : Finset (Fin (d + 1)), s.card ≤ d →
        Module.finrank ℝ
          (⨅ i ∈ s, (H i).boundaryAffineSubspace).direction = d - s.card := by
  have hdir : ∀ s : Finset (Fin (d + 1)),
      (⨅ i ∈ s, (H i).boundaryAffineSubspace).direction =
        (Submodule.span ℝ (Set.range (fun i : s ↦ (H i.1).normal)))ᗮ := by
    intro s
    have hmem_iInf : ∀ x : EuclideanSpace ℝ (Fin d),
        x ∈ (⨅ i ∈ s, (H i).boundaryAffineSubspace) ↔
          ∀ i ∈ s, x ∈ (H i).boundaryAffineSubspace := fun x ↦ by
      have hpt : ∀ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          x ∈ A ↔ affineSpan ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))) ≤ A := fun A ↦ by
        rw [affineSpan_le, Set.singleton_subset_iff, SetLike.mem_coe]
      rw [hpt, le_iInf_iff]
      exact forall_congr' fun i ↦ by rw [le_iInf_iff]; exact forall_congr' fun _ ↦ (hpt _).symm
    have hq : q ∈ ⨅ i ∈ s, (H i).boundaryAffineSubspace := by
      rw [hmem_iInf]
      intro i _
      rw [← SetLike.mem_coe, (H i).coe_boundaryAffineSubspace]
      exact (H i).self_mem_boundary
    ext v
    have hmem_dir : v ∈ (⨅ i ∈ s, (H i).boundaryAffineSubspace).direction ↔
        ∀ i ∈ s, v ∈ (H i).boundaryAffineSubspace.direction := by
      have h1 : v ∈ (⨅ i ∈ s, (H i).boundaryAffineSubspace).direction ↔
          v +ᵥ q ∈ ⨅ i ∈ s, (H i).boundaryAffineSubspace :=
        (AffineSubspace.vadd_mem_iff_mem_direction v hq).symm
      rw [h1, hmem_iInf]
      refine forall₂_congr fun i _ ↦ ?_
      have hqi : q ∈ (H i).boundaryAffineSubspace := by
        rw [← SetLike.mem_coe, (H i).coe_boundaryAffineSubspace]
        exact (H i).self_mem_boundary
      exact AffineSubspace.vadd_mem_iff_mem_direction v hqi
    rw [hmem_dir, Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hvi := hv i hi
        simp only [ClosedHalfspace.boundaryAffineSubspace, AffineSubspace.direction_mk',
          LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hvi
        exact hvi
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
    · intro hv i hi
      simp only [ClosedHalfspace.boundaryAffineSubspace, AffineSubspace.direction_mk',
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact hv (H i).normal (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  constructor
  · intro hgp s hs
    rw [hdir s]
    have hli := hgp s hs
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range (fun i : s ↦ (H i.1).normal)))
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : s ↦ (H i.1).normal))) =
        s.card := by
      rw [finrank_span_eq_card hli, Fintype.card_coe]
    rw [finrank_euclideanSpace_fin, hspan] at hsum
    omega
  · intro hfr s hs
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range (fun i : s ↦ (H i.1).normal)))
    rw [← hdir s, hfr s hs, finrank_euclideanSpace_fin] at hsum
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : s ↦ (H i.1).normal))) =
        Fintype.card s := by
      rw [Fintype.card_coe]; omega
    have hker : Module.finrank ℝ (LinearMap.ker
        (Fintype.linearCombination ℝ (fun i : s ↦ (H i.1).normal))) = 0 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker
        (Fintype.linearCombination ℝ (fun i : s ↦ (H i.1).normal))
      rw [Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card, hspan] at hrk
      omega
    exact Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have hmem : g ∈ LinearMap.ker
          (Fintype.linearCombination ℝ (fun i : s ↦ (H i.1).normal)) := by
        simpa [LinearMap.mem_ker, Fintype.linearCombination_apply] using hg
      have hbot : LinearMap.ker
          (Fintype.linearCombination ℝ (fun i : s ↦ (H i.1).normal)) = ⊥ :=
        Submodule.finrank_eq_zero.mp hker
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrFun hmem

/-- Reversing all normals preserves `HalfspacesInGeneralPosition`. -/
theorem HalfspacesInGeneralPosition.opposite {q : EuclideanSpace ℝ (Fin d)}
    {H : Fin (d + 1) → ClosedHalfspace d q} (hH : HalfspacesInGeneralPosition H) :
    HalfspacesInGeneralPosition (fun i ↦ (H i).opposite) := by
  intro s hs
  have hli := hH s hs
  have hneg : (fun i : s ↦ ((H i.1).opposite).normal) =
      ((-1 : ℝˣ) • fun i : s ↦ (H i.1).normal) := by
    funext i; simp [ClosedHalfspace.opposite]
  rw [hneg]
  exact hli.units_smul (fun _ ↦ (-1 : ℝˣ))

/-- `H` has `d - 1` points of `S` on its bounding hyperplane (`main.tex:209, 248, 259`). -/
def BoundaryContainsPoints {q : EuclideanSpace ℝ (Fin d)}
    (H : ClosedHalfspace d q) (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T ⊆ S ∧ T.card = d - 1 ∧ ∀ x ∈ T, x ∈ H.boundary

/-- Characterization of `BoundaryContainsPoints`. -/
theorem boundaryContainsPoints_iff {q : EuclideanSpace ℝ (Fin d)}
    {H : ClosedHalfspace d q} {S : Finset (EuclideanSpace ℝ (Fin d))} :
    BoundaryContainsPoints H S ↔
      ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
        T ⊆ S ∧ T.card = d - 1 ∧ ∀ x ∈ T, x ∈ H.boundary :=
  Iff.rfl

end Halfspaces

section GeneralPositionHelpers

variable {d : ℕ}

/-- A set `S ⊆ ℝ^d` is in *general position* if its points, viewed via the canonical inclusion
`S → ℝ^d`, satisfy `EuclideanSpace.InGeneralPosition` (i.e. every finite subset of cardinality at
most `d + 1` is affinely independent). -/
abbrev InGeneralPositionSet (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  EuclideanSpace.InGeneralPosition ((↑) : S → EuclideanSpace ℝ (Fin d))

/-- Characterization of `InGeneralPositionSet S` in terms of finite subsets of `S`. -/
theorem inGeneralPositionSet_iff {S : Set (EuclideanSpace ℝ (Fin d))} :
    InGeneralPositionSet S ↔
      ∀ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
        T.card ≤ d + 1 → AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) := by
  classical
  constructor
  · intro hS T hTS hcard
    let s : Finset S := T.attach.map
      ⟨fun x ↦ ⟨x.1, hTS x.2⟩, fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hs_card : s.card ≤ d + 1 := by simpa [s] using hcard
    have hli := hS s hs_card
    let e : T ↪ s :=
      ⟨fun x ↦ ⟨⟨x.1, hTS x.2⟩, Finset.mem_map.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩,
        fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)⟩
    exact hli.comp_embedding e
  · intro hT s hs
    let T : Finset (EuclideanSpace ℝ (Fin d)) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTS : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
      exact y.2
    have hTcard : T.card ≤ d + 1 := by simpa [T] using hs
    let e : s ↪ T :=
      ⟨fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
        fun a b h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
    exact (hT T hTS hTcard).comp_embedding e

/-- Any set in general position satisfies `EuclideanSpace.InAffineGeneralPosition`. -/
theorem InGeneralPositionSet.inAffineGeneralPosition {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : InGeneralPositionSet S) : EuclideanSpace.InAffineGeneralPosition S := by
  rw [EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent]
  intro T hTS hcard
  exact inGeneralPositionSet_iff.mp hS T hTS hcard.le

/-- Conversely, for a finite set of cardinality at least `d + 1`, `InAffineGeneralPosition` implies
`InGeneralPositionSet`. -/
theorem inGeneralPositionSet_of_inAffineGeneralPosition {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hcard : d + 1 ≤ S.card)
    (hS : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin d)))) :
    InGeneralPositionSet (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [inGeneralPositionSet_iff]
  intro T hTS hTcard
  have hTS' : T ⊆ S := Finset.coe_subset.mp hTS
  have hdiff : d + 1 - T.card ≤ (S \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS']
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint T U :=
    Finset.disjoint_left.mpr fun x hxT hxU ↦ (Finset.mem_sdiff.mp (hUsub hxU)).2 hxT
  let V : Finset (EuclideanSpace ℝ (Fin d)) := T ∪ U
  have hVS : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxT | hxU
    · exact hTS hxT
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hUsub hxU)).1
  have hVcard : V.card = d + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  have hVind := (EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent _).mp hS V hVS hVcard
  let e : T ↪ V :=
    ⟨fun x ↦ ⟨x.1, Finset.mem_union_left U x.2⟩,
      fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  exact hVind.comp_embedding e

/-- Monotonicity of `InGeneralPositionSet` under subsets. -/
theorem InGeneralPositionSet.subset {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₂ : InGeneralPositionSet S₂) (hsub : S₁ ⊆ S₂) : InGeneralPositionSet S₁ := by
  rw [inGeneralPositionSet_iff] at hS₂ ⊢
  intro T hTS₁ hcard
  exact hS₂ T (hTS₁.trans hsub) hcard

/-- Translation preserves `InGeneralPositionSet`. -/
theorem InGeneralPositionSet.image_add {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : InGeneralPositionSet S) (v : EuclideanSpace ℝ (Fin d)) :
    InGeneralPositionSet ((· + v) '' S) := by
  classical
  rw [inGeneralPositionSet_iff] at hS ⊢
  intro T hTS hcard
  let T' : Finset (EuclideanSpace ℝ (Fin d)) := T.image (· - v)
  have hT'S : (T' : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
    rcases hTS (Finset.mem_coe.mpr hy) with ⟨z, hz, rfl⟩
    simpa using hz
  have hT'card : T'.card ≤ d + 1 := le_trans Finset.card_image_le hcard
  have hind := hS T' hT'S hT'card
  let e : T ↪ T' :=
    ⟨fun x ↦ ⟨x.1 - v, Finset.mem_image_of_mem _ x.2⟩,
      fun a b h ↦ Subtype.ext (by
        have h1 : a.1 - v = b.1 - v := congrArg Subtype.val h
        have h2 := congrArg (· + v) h1
        simpa using h2)⟩
  have hcomp := (hind.comp_embedding e).vadd (v := v)
  convert hcomp using 1
  funext x
  change (x : EuclideanSpace ℝ (Fin d)) = v + ((x : EuclideanSpace ℝ (Fin d)) - v)
  abel

/-- If `insert 0 S` is in general position and `0 ∉ S`, any finite subset `T ⊆ S` of size at most
`d` is linearly independent. -/
theorem linearIndependent_of_inGeneralPosition_insert_zero
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hgp : InGeneralPositionSet (insert 0 S)) (h0 : (0 : _) ∉ S)
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hTS : (T : Set _) ⊆ S) (hcard : T.card ≤ d) :
    LinearIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) := by
  classical
  have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∉ T := fun h ↦ h0 (hTS h)
  let U : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 T
  have hUS : (U : Set _) ⊆ insert 0 S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxT
    · exact Set.mem_insert 0 S
    · exact Set.mem_insert_of_mem 0 (hTS hxT)
  have hUcard : U.card ≤ d + 1 := by
    rw [Finset.card_insert_of_notMem h0T]
    omega
  have haff : AffineIndependent ℝ ((↑) : U → EuclideanSpace ℝ (Fin d)) :=
    inGeneralPositionSet_iff.mp hgp U hUS hUcard
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := Finset.mem_insert_self 0 T
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨0, h0U⟩ : U)] at haff
  let e : T ↪ {x : U // x ≠ ⟨0, h0U⟩} :=
    ⟨fun x ↦ ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun h ↦ h0T (by
      have hx0 : (x : EuclideanSpace ℝ (Fin d)) = 0 := congrArg (fun z : U ↦ z.1) h
      exact hx0 ▸ x.2)⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)⟩
  have hcomp := haff.comp e e.injective
  convert hcomp using 1
  funext x
  simp only [Function.comp_apply, vsub_eq_sub, sub_zero]
  rfl

/-- Any `≤ d` points of `S` (indexed injectively) are linearly independent after translating by
`-q`, provided `insert q S` is in general position and `q ∉ S`. -/
theorem linearIndependent_sub_of_inGeneralPosition
    {S : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q S)) (hq : q ∉ S)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι ≤ d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ S) (hinj : Function.Injective p) :
    LinearIndependent ℝ (fun i ↦ p i - q) := by
  classical
  have hgp0 : InGeneralPositionSet (insert 0 ((· + (-q)) '' S)) := by
    have h := hgp.image_add (-q)
    simpa [Set.image_insert_eq] using h
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (· + (-q)) '' S := by
    rintro ⟨x, hx, hxq⟩
    have : x = q := by
      have := congrArg (· + q) hxq
      simpa using this
    exact hq (this ▸ hx)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (fun i ↦ p i - q)
  have hTS : (T : Set _) ⊆ (· + (-q)) '' S := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    exact ⟨p i, hp i, by simp [sub_eq_add_neg]⟩
  have hTcard : T.card ≤ d := by
    calc
      T.card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
      _ ≤ d := hcard
  have hli := linearIndependent_of_inGeneralPosition_insert_zero hgp0 h0 hTS hTcard
  let e : ι ↪ T :=
    ⟨fun i ↦ ⟨p i - q, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
      fun i j h ↦ hinj (sub_left_injective (congrArg Subtype.val h))⟩
  exact hli.comp e e.injective

/-- If `insert q S` is in general position with `q ∉ S`, and `p : Fin (d + 1) → ℝ^d` is an
injective family in `S` with `q ∈ convexHull ℝ (Set.range p)`, then `q` is a *strictly positive*
convex combination of `p`: there exist `w : Fin (d + 1) → ℝ` with `∀ i, 0 < w i`, `∑ i, w i = 1`,
and `∑ i, w i • (p i - q) = 0`. -/
theorem mem_convexHull_pos_weights_of_inGeneralPosition
    {S : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q S)) (hq : q ∉ S)
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ S)
    (hinj : Function.Injective p) (hmem : q ∈ convexHull ℝ (Set.range p)) :
    ∃ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • (p i - q) = 0 := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  rcases hmem with ⟨s, w', hw'_nonneg, hw'_sum, hcomb⟩
  let w : Fin (d + 1) → ℝ := fun i ↦ if i ∈ s then w' i else 0
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
    by_cases hi : i ∈ s
    · simp [w, hi, hw'_nonneg i hi]
    · simp [w, hi]
  have hw_sum : ∑ i, w i = 1 := by
    have : ∑ i : Fin (d + 1), w i = ∑ i ∈ s, w' i := by
      simp [w, Finset.sum_ite_mem]
    rw [this, hw'_sum]
  have hw_comb : ∑ i, w i • (p i - q) = 0 := by
    have h1 : ∑ i : Fin (d + 1), w i • p i = q := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination s p _ hw'_sum]
      simp [w, Finset.sum_ite_mem]
    calc
      ∑ i, w i • (p i - q) = (∑ i, w i • p i) - (∑ i, w i) • q := by
        simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = q - (1 : ℝ) • q := by rw [h1, hw_sum]
      _ = 0 := by simp
  refine ⟨w, fun i ↦ ?_, hw_sum, hw_comb⟩
  by_contra hnotpos
  have hwi0 : w i = 0 := le_antisymm (not_lt.mp hnotpos) (hw_nonneg i)
  have hli := linearIndependent_sub_of_inGeneralPosition hgp hq
    (ι := {j : Fin (d + 1) // j ≠ i})
    (by simp [Fintype.card_subtype_compl])
    (p := fun j ↦ p j.1) (fun j ↦ hp j.1)
    (fun a b h ↦ Subtype.ext (hinj h))
  have hsub_sum : ∑ j : {j : Fin (d + 1) // j ≠ i}, w j.1 • (p j.1 - q) = 0 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
      (fun j ↦ w j • (p j - q)) (Finset.mem_univ i)
    rw [hwi0, zero_smul, zero_add, hw_comb] at hsplit
    rw [← hsplit]
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hall0 : ∀ j : {j : Fin (d + 1) // j ≠ i}, w j.1 = 0 :=
    fun j ↦ (Fintype.linearIndependent_iff.mp hli) (fun k ↦ w k.1) hsub_sum j
  have hzero : ∑ j : Fin (d + 1), w j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; exact hwi0
    · exact hall0 ⟨j, hji⟩
  linarith

/-- If `insert q S` is in general position with `q ∉ S`, and `P₀, …, P_d ⊆ S` are nonempty subsets
whose every transversal contains `q` in its convex hull, then `P₀, …, P_d` are automatically
pairwise disjoint (hence `Encloses P q`). -/
theorem encloses_of_nonempty_of_inGeneralPosition
    {S : Finset (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)}
    (hgp : InGeneralPositionSet (insert q (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hq : q ∉ S)
    {P : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, P i ⊆ S) (hne : ∀ i, (P i).Nonempty)
    (htrans : ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, p i ∈ P i) → q ∈ convexHull ℝ (Set.range p)) :
    Encloses P q := by
  classical
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_, htrans⟩
  choose f hf using hne
  let p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ if k = i then x else if k = j then x else f k
  have hp : ∀ k, p k ∈ P k := fun k ↦ by
    dsimp [p]
    split_ifs with h1 h2
    · exact h1 ▸ hxi
    · exact h2 ▸ hxj
    · exact hf k
  have hmem := htrans p hp
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image p
  have hTcard : T.card ≤ d := by
    have hsub_erase : T ⊆ (Finset.univ.erase j).image p := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      by_cases hkj : k = j
      · subst hkj
        refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, ?_⟩
        simp [p, hij.symm]
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, rfl⟩
    calc
      T.card ≤ ((Finset.univ.erase j).image p).card := Finset.card_le_card hsub_erase
      _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ = d := by simp
  have hTS : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, _, rfl⟩
    exact Finset.mem_coe.mpr (hsub k (hp k))
  have hli := linearIndependent_sub_of_inGeneralPosition hgp hq
    (ι := T) (by simpa using hTcard) (p := Subtype.val)
    (fun y ↦ hTS y.2) Subtype.val_injective
  have hrange : Set.range p = (T : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [T]
  rw [hrange, convexHull_eq_union_convexHull_finite_subsets] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨U, hUT, hqU⟩
  rw [Finset.convexHull_eq] at hqU
  rcases hqU with ⟨w, hw0, hw1, hcomb⟩
  have hsub0 : ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) •
      ((y : EuclideanSpace ℝ (Fin d)) - q) = 0 := by
    have hsum_eq : ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) •
        (y : EuclideanSpace ℝ (Fin d)) = q := by
      rw [← hcomb, U.centerMass_eq_of_sum_1 id hw1]
      have hU_sub : U ⊆ T := Finset.coe_subset.mp hUT
      calc
        ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) •
            (y : EuclideanSpace ℝ (Fin d))
          = ∑ y ∈ T, (if y ∈ U then w y else 0) • y :=
              Finset.sum_coe_sort T (fun y ↦ (if y ∈ U then w y else 0) • y)
        _ = ∑ y ∈ T, if y ∈ U then w y • y else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
        _ = ∑ y ∈ U, w y • y := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU_sub]
    have hw_sum : ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) = 1 := by
      have hU_sub : U ⊆ T := Finset.coe_subset.mp hUT
      calc
        ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0)
          = ∑ y ∈ T, if y ∈ U then w y else 0 :=
              Finset.sum_coe_sort T (fun y ↦ if y ∈ U then w y else 0)
        _ = ∑ y ∈ U, w y := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU_sub]
        _ = 1 := hw1
    calc
      ∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) •
          ((y : EuclideanSpace ℝ (Fin d)) - q)
        = (∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0) •
            (y : EuclideanSpace ℝ (Fin d))) -
          (∑ y : T, (if (y : EuclideanSpace ℝ (Fin d)) ∈ U then w y else 0)) • q := by
            simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = q - (1 : ℝ) • q := by rw [hsum_eq, hw_sum]
      _ = 0 := by simp
  have hall0 := Fintype.linearIndependent_iff.mp hli _ hsub0
  have hw_zero : ∑ y ∈ U, w y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyT : y ∈ T := Finset.coe_subset.mp hUT hy
    simpa [hy] using hall0 ⟨y, hyT⟩
  linarith

end GeneralPositionHelpers

end Papers.arxiv_2402_12371
