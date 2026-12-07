module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Euclidean Local-to-Global Maximum Matchings

Core definitions and semantic API for formalizing Biniaz, Maheshwari, and Smid,
*Euclidean Maximum Matchings in the Plane---Local to Global* (`arXiv:2405.20424`).

## Main definitions

* `Papers.arxiv_2405_20424.Plane`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2405_20424.matchingWeight`: total weight of a `TauCeti.PerfectMatching`.
* `Papers.arxiv_2405_20424.IsGlobalMaxMatching` / `IsKLocalMaxMatching`: globally and
  `k`-locally maximum-weight matchings on a finite vertex set.
* `Papers.arxiv_2405_20424.IsGlobalMinMatching` / `IsKLocalMinMatching`: globally and
  `k`-locally minimum-weight matchings.
* `Papers.arxiv_2405_20424.muRatio`: the infimum length ratio `μ_k` of `k`-local to global
  Euclidean maximum matchings over all finite planar point sets.
* `Papers.arxiv_2405_20424.diametralDisk` and `Papers.arxiv_2405_20424.fingerhutEllipse`:
  diametral disks and eccentricity-`√3 / 2` ellipses of matching edges.
* `Papers.arxiv_2405_20424.SegmentsCross`, `IsPairwiseCrossingMatching`,
  `InGeneralPosition`: crossing segments, pairwise crossing matchings, and general position.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2405_20424

/-- The Euclidean plane `ℝ²` equipped with its canonical inner product and Euclidean metric. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane`. -/
noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by rfl

@[simp]
theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by rfl

theorem mkPt_inj {x₁ y₁ x₂ y₂ : ℝ} (h : mkPt x₁ y₁ = mkPt x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simpa [mkPt] using h0
  · have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simpa [mkPt] using h1

/-- Exact squared Euclidean distance formula in coordinates of `Plane`. -/
theorem dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Euclidean distance formula in coordinates of `Plane`. -/
theorem dist_eq_sqrt (p q : Plane) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_eq, Real.sqrt_sq dist_nonneg]

/-- Exact inner product formula in coordinates of `Plane`. -/
theorem inner_eq (p q : Plane) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Squared norm formula in coordinates of `Plane`. -/
theorem norm_sq_eq (p : Plane) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h := dist_sq_eq p 0
  simpa using h

/-- The 2D signed cross product (oriented determinant) `(b - a) × (c - a)`. -/
def orient2 (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orient2_eq (a b c : Plane) :
    orient2 a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

theorem orient2_swap_bc (a b c : Plane) : orient2 a c b = -orient2 a b c := by
  unfold orient2
  ring

theorem orient2_swap_ab (a b c : Plane) : orient2 b a c = -orient2 a b c := by
  unfold orient2
  ring

theorem orient2_cycle (a b c : Plane) : orient2 b c a = orient2 a b c := by
  unfold orient2
  ring

theorem orient2_self_right (a b : Plane) : orient2 a b b = 0 := by
  unfold orient2
  ring

theorem orient2_self_left (a b : Plane) : orient2 a a b = 0 := by
  unfold orient2
  ring

theorem orient2_self_mid (a b : Plane) : orient2 a b a = 0 := by
  unfold orient2
  ring

/-! ### Perfect matchings, weights, and local/global optimality -/

/-- Total edge weight of a perfect matching `M` on a finite vertex set `V` with edge weight `w`.
Each unordered edge `{v, M v}` is summed over both orientations and divided by `2`. -/
noncomputable def matchingWeight {V : Type*} [Fintype V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, w v (M.val v)

theorem matchingWeight_eq {V : Type*} [Fintype V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) :
    matchingWeight w M = (1 / 2 : ℝ) * ∑ v : V, w v (M.val v) := by rfl

theorem two_mul_matchingWeight {V : Type*} [Fintype V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) :
    2 * matchingWeight w M = ∑ v : V, w v (M.val v) := by
  rw [matchingWeight]
  ring

theorem matchingWeight_nonneg {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) (M : TauCeti.PerfectMatching V) :
    0 ≤ matchingWeight w M := by
  rw [matchingWeight]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ hw v (M.val v))

/-- A subset `S` of vertices is invariant under a perfect matching `M` if every matched pair
either lies entirely in `S` or is disjoint from `S`. -/
def IsMatchingInvariant {V : Type*} (M : TauCeti.PerfectMatching V) (S : Finset V) : Prop :=
  ∀ v ∈ S, M.val v ∈ S

theorem isMatchingInvariant_iff {V : Type*} {M : TauCeti.PerfectMatching V} {S : Finset V} :
    IsMatchingInvariant M S ↔ ∀ v ∈ S, M.val v ∈ S := Iff.rfl

/-- Restriction of a perfect matching `M` to an `M`-invariant `Finset V`. -/
def restrictMatching {V : Type*} (M : TauCeti.PerfectMatching V) (S : Finset V)
    (hS : IsMatchingInvariant M S) : TauCeti.PerfectMatching S :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun x : S ↦ ⟨M.val x.1, hS x.1 x.2⟩)
    (fun x ↦ Subtype.ext (M.apply_apply x.1))
    (fun x h ↦ M.apply_ne x.1 (congrArg Subtype.val h))

@[simp]
theorem restrictMatching_val {V : Type*} (M : TauCeti.PerfectMatching V) (S : Finset V)
    (hS : IsMatchingInvariant M S) (x : S) :
    ((restrictMatching M S hS).val x : V) = M.val x.1 := by
  exact congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ x)

/-- Glue a matching on an `M`-invariant subset `S` with the restriction of `M` on `Sᶜ`. -/
def spliceMatching {V : Type*} [DecidableEq V] (M : TauCeti.PerfectMatching V) (S : Finset V)
    (hS : IsMatchingInvariant M S) (N : TauCeti.PerfectMatching S) :
    TauCeti.PerfectMatching V :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun v ↦ if hv : v ∈ S then (N.val ⟨v, hv⟩).1 else M.val v)
    (by
      intro v
      by_cases hv : v ∈ S
      · have hNv : (N.val ⟨v, hv⟩).1 ∈ S := (N.val ⟨v, hv⟩).2
        simp only [hv, ↓reduceDIte, hNv]
        exact congrArg Subtype.val (N.apply_apply ⟨v, hv⟩)
      · have hMv : M.val v ∉ S := fun h ↦ hv (by simpa [M.apply_apply] using hS _ h)
        simp only [hv, ↓reduceDIte, hMv]
        exact M.apply_apply v)
    (by
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceDIte]
        intro h
        exact N.apply_ne ⟨v, hv⟩ (Subtype.ext h)
      · simp only [hv, ↓reduceDIte]
        exact M.apply_ne v)

theorem spliceMatching_val_of_mem {V : Type*} [DecidableEq V] (M : TauCeti.PerfectMatching V)
    (S : Finset V) (hS : IsMatchingInvariant M S) (N : TauCeti.PerfectMatching S)
    {v : V} (hv : v ∈ S) :
    (spliceMatching M S hS N).val v = (N.val ⟨v, hv⟩).1 := by
  have h := TauCeti.PerfectMatching.ofInvolutive_apply
    (f := fun v ↦ if hv : v ∈ S then (N.val ⟨v, hv⟩).1 else M.val v)
    (by
      intro u
      by_cases hu : u ∈ S
      · have hNu : (N.val ⟨u, hu⟩).1 ∈ S := (N.val ⟨u, hu⟩).2
        simp only [hu, ↓reduceDIte, hNu]
        exact congrArg Subtype.val (N.apply_apply ⟨u, hu⟩)
      · have hMu : M.val u ∉ S := fun h ↦ hu (by simpa [M.apply_apply] using hS _ h)
        simp only [hu, ↓reduceDIte, hMu]
        exact M.apply_apply u)
    (by
      intro u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceDIte]
        intro h
        exact N.apply_ne ⟨u, hu⟩ (Subtype.ext h)
      · simp only [hu, ↓reduceDIte]
        exact M.apply_ne u) v
  simpa [spliceMatching, hv] using h

theorem spliceMatching_val_of_notMem {V : Type*} [DecidableEq V] (M : TauCeti.PerfectMatching V)
    (S : Finset V) (hS : IsMatchingInvariant M S) (N : TauCeti.PerfectMatching S)
    {v : V} (hv : v ∉ S) :
    (spliceMatching M S hS N).val v = M.val v := by
  have h := TauCeti.PerfectMatching.ofInvolutive_apply
    (f := fun v ↦ if hv : v ∈ S then (N.val ⟨v, hv⟩).1 else M.val v)
    (by
      intro u
      by_cases hu : u ∈ S
      · have hNu : (N.val ⟨u, hu⟩).1 ∈ S := (N.val ⟨u, hu⟩).2
        simp only [hu, ↓reduceDIte, hNu]
        exact congrArg Subtype.val (N.apply_apply ⟨u, hu⟩)
      · have hMu : M.val u ∉ S := fun h ↦ hu (by simpa [M.apply_apply] using hS _ h)
        simp only [hu, ↓reduceDIte, hMu]
        exact M.apply_apply u)
    (by
      intro u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceDIte]
        intro h
        exact N.apply_ne ⟨u, hu⟩ (Subtype.ext h)
      · simp only [hu, ↓reduceDIte]
        exact M.apply_ne u) v
  simpa [spliceMatching, hv] using h

theorem matchingWeight_splice {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) (S : Finset V) (hS : IsMatchingInvariant M S)
    (N : TauCeti.PerfectMatching S) :
    matchingWeight w (spliceMatching M S hS N) - matchingWeight w M =
      matchingWeight (fun x y : S ↦ w x.1 y.1) N -
        matchingWeight (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS) := by
  have h1 : ∀ f : V → ℝ, ∑ v : V, f v = (∑ v ∈ S, f v) + ∑ v ∈ Sᶜ, f v := fun f ↦ by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hsplice : ∑ v : V, w v ((spliceMatching M S hS N).val v) =
      (∑ x : S, w x.1 (N.val x).1) + ∑ v ∈ Sᶜ, w v (M.val v) := by
    rw [h1]
    congr 1
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [spliceMatching_val_of_mem M S hS N x.2]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [spliceMatching_val_of_notMem M S hS N (Finset.mem_compl.mp hv)]
  have hM : ∑ v : V, w v (M.val v) =
      (∑ x : S, w x.1 (M.val x.1)) + ∑ v ∈ Sᶜ, w v (M.val v) := by
    rw [h1, ← Finset.sum_coe_sort S]
  simp only [matchingWeight, hsplice, hM, restrictMatching_val]
  ring

/-- A perfect matching `M` is **globally maximum** with respect to weight `w` if no perfect
matching on `V` has strictly larger total weight. -/
def IsGlobalMaxMatching {V : Type*} [Fintype V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) : Prop :=
  ∀ M' : TauCeti.PerfectMatching V, matchingWeight w M' ≤ matchingWeight w M

theorem isGlobalMaxMatching_iff {V : Type*} [Fintype V] {w : V → V → ℝ}
    {M : TauCeti.PerfectMatching V} :
    IsGlobalMaxMatching w M ↔
      ∀ M' : TauCeti.PerfectMatching V, matchingWeight w M' ≤ matchingWeight w M := Iff.rfl

/-- A perfect matching `M` on `2n` vertices is **`k`-local maximum** (`k ≤ n`, i.e. `2k ≤ |V|`)
if every subset of `k` edges of `M` is a maximum-weight matching on its `2k` endpoints. -/
def IsKLocalMaxMatching {V : Type*} [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (M : TauCeti.PerfectMatching V) : Prop :=
  2 * k ≤ Fintype.card V ∧
    ∀ (S : Finset V) (hS : IsMatchingInvariant M S), S.card = 2 * k →
      IsGlobalMaxMatching (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS)

theorem isKLocalMaxMatching_iff {V : Type*} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {M : TauCeti.PerfectMatching V} :
    IsKLocalMaxMatching w k M ↔
      2 * k ≤ Fintype.card V ∧
        ∀ (S : Finset V) (hS : IsMatchingInvariant M S), S.card = 2 * k →
          IsGlobalMaxMatching (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS) := Iff.rfl

theorem IsKLocalMaxMatching.card_le {V : Type*} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {M : TauCeti.PerfectMatching V} (hM : IsKLocalMaxMatching w k M) :
    2 * k ≤ Fintype.card V := hM.1

theorem IsKLocalMaxMatching.local_max {V : Type*} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {M : TauCeti.PerfectMatching V} (hM : IsKLocalMaxMatching w k M)
    {S : Finset V} (hS : IsMatchingInvariant M S) (hScard : S.card = 2 * k) :
    IsGlobalMaxMatching (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS) :=
  hM.2 S hS hScard

/-- Any `M`-invariant subset has even cardinality. -/
theorem even_card_of_isMatchingInvariant {V : Type*} (M : TauCeti.PerfectMatching V)
    {S : Finset V} (hS : IsMatchingInvariant M S) : Even S.card := by
  classical
  have hcard : ∀ n : ℕ, ∀ T : Finset V, T.card = n → IsMatchingInvariant M T → Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTn hT
      by_cases hne : T.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hMx : M.val x ∈ T := hT x hx
        have hne_x : M.val x ≠ x := M.apply_ne x
        let T' := (T.erase x).erase (M.val x)
        have hT'inv : IsMatchingInvariant M T' := by
          intro y hy
          have hy1 : y ≠ M.val x := (Finset.mem_erase.mp hy).1
          have hy2 : y ∈ T.erase x := (Finset.mem_erase.mp hy).2
          have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
          have hy4 : y ∈ T := (Finset.mem_erase.mp hy2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hT y hy4⟩⟩
          · intro h
            exact hy3 (by simpa [M.apply_apply] using congrArg M.val h)
          · intro h
            exact hy1 (by simpa [M.apply_apply] using congrArg M.val h)
        have hMx_in : M.val x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne_x, hMx⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hMx_in
          have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          omega
        have hev' : Even T'.card := ih T'.card (by omega) T' rfl hT'inv
        rw [← hcard']
        exact hev'.add even_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Even.zero
  exact hcard S.card S rfl hS

/-- An `M`-invariant subset of cardinality `2j ≤ 2k ≤ |V|` can be extended to an `M`-invariant
subset of cardinality `2k`. -/
theorem exists_superset_isMatchingInvariant {V : Type*} [Fintype V]
    (M : TauCeti.PerfectMatching V) {S : Finset V} (hS : IsMatchingInvariant M S)
    {k : ℕ} (hSk : S.card ≤ 2 * k) (hkV : 2 * k ≤ Fintype.card V) :
    ∃ T : Finset V, S ⊆ T ∧ IsMatchingInvariant M T ∧ T.card = 2 * k := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, 2 * k - S.card = 2 * m := by
    obtain ⟨r, hr⟩ := even_card_of_isMatchingInvariant M hS
    exact ⟨k - r, by omega⟩
  induction m generalizing S with
  | zero =>
    exact ⟨S, Finset.Subset.refl _, hS, by omega⟩
  | succ m ih =>
    have hlt : S.card < Fintype.card V := by omega
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : Fintype.card V ≤ S.card := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx⟩ := hne
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hMxS : M.val x ∉ S := fun h ↦ hxS (by simpa [M.apply_apply] using hS _ h)
    have hne_x : M.val x ≠ x := M.apply_ne x
    let S' := insert (M.val x) (insert x S)
    have hS'inv : IsMatchingInvariant M S' := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · simp [S', M.apply_apply]
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · simp [S']
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hS y hy2))
    have hcard' : S'.card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hxS]
      simp [hne_x, hMxS]
    have hsub : S ⊆ S' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
    obtain ⟨T, hST, hTinv, hTcard⟩ := ih hS'inv (by omega) (by omega)
    exact ⟨T, hsub.trans hST, hTinv, hTcard⟩

/-- A `k`-local maximum matching is also `j`-local maximum for every `j ≤ k`. -/
theorem IsKLocalMaxMatching.le {V : Type*} [Fintype V] {w : V → V → ℝ} {j k : ℕ}
    {M : TauCeti.PerfectMatching V} (hM : IsKLocalMaxMatching w k M) (hjk : j ≤ k) :
    IsKLocalMaxMatching w j M := by
  classical
  refine ⟨by have := hM.1; omega, fun S hS hScard N ↦ ?_⟩
  obtain ⟨T, hST, hTinv, hTcard⟩ :=
    exists_superset_isMatchingInvariant M hS (by omega) hM.1
  let S_in_T : Finset T := T.attach.filter fun t ↦ t.1 ∈ S
  have hS_in_T_inv : IsMatchingInvariant (restrictMatching M T hTinv) S_in_T := by
    intro t ht
    have htS : t.1 ∈ S := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    rw [restrictMatching_val]
    exact hS t.1 htS
  let eST : S ≃ S_in_T :=
    { toFun := fun x ↦ ⟨⟨x.1, hST x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩⟩
      invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let N_in_T : TauCeti.PerfectMatching S_in_T :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun y ↦ eST (N.val (eST.symm y)))
      (fun y ↦ by simp)
      (fun y h ↦ N.apply_ne (eST.symm y) (eST.injective (by simpa using h)))
  let M_T := restrictMatching M T hTinv
  let N_full : TauCeti.PerfectMatching T := spliceMatching M_T S_in_T hS_in_T_inv N_in_T
  have hmaxT : matchingWeight (fun x y : T ↦ w x.1 y.1) N_full ≤
      matchingWeight (fun x y : T ↦ w x.1 y.1) M_T := hM.2 T hTinv hTcard N_full
  have hdiff := matchingWeight_splice (fun x y : T ↦ w x.1 y.1) M_T S_in_T hS_in_T_inv N_in_T
  have hwN : matchingWeight (fun x y : S_in_T ↦ w x.1.1 y.1.1) N_in_T =
      matchingWeight (fun x y : S ↦ w x.1 y.1) N := by
    simp only [matchingWeight]
    congr 1
    exact Fintype.sum_equiv eST.symm _ _ fun y ↦ by
      simp [N_in_T, eST]
  have hwM : matchingWeight (fun x y : S_in_T ↦ w x.1.1 y.1.1)
      (restrictMatching M_T S_in_T hS_in_T_inv) =
      matchingWeight (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS) := by
    simp only [matchingWeight]
    congr 1
    exact Fintype.sum_equiv eST.symm _ _ fun y ↦ by
      simp [M_T, eST]
  linarith

/-- A perfect matching `M` is **globally minimum** with respect to weight `w` if no perfect
matching on `V` has strictly smaller total weight. -/
def IsGlobalMinMatching {V : Type*} [Fintype V] (w : V → V → ℝ)
    (M : TauCeti.PerfectMatching V) : Prop :=
  ∀ M' : TauCeti.PerfectMatching V, matchingWeight w M ≤ matchingWeight w M'

theorem isGlobalMinMatching_iff {V : Type*} [Fintype V] {w : V → V → ℝ}
    {M : TauCeti.PerfectMatching V} :
    IsGlobalMinMatching w M ↔
      ∀ M' : TauCeti.PerfectMatching V, matchingWeight w M ≤ matchingWeight w M' := Iff.rfl

/-- A perfect matching `M` on `2n` vertices is **`k`-local minimum** (`2k ≤ |V|`) if every
subset of `k` edges of `M` is a minimum-weight matching on its `2k` endpoints. -/
def IsKLocalMinMatching {V : Type*} [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (M : TauCeti.PerfectMatching V) : Prop :=
  2 * k ≤ Fintype.card V ∧
    ∀ (S : Finset V) (hS : IsMatchingInvariant M S), S.card = 2 * k →
      IsGlobalMinMatching (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS)

theorem isKLocalMinMatching_iff {V : Type*} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {M : TauCeti.PerfectMatching V} :
    IsKLocalMinMatching w k M ↔
      2 * k ≤ Fintype.card V ∧
        ∀ (S : Finset V) (hS : IsMatchingInvariant M S), S.card = 2 * k →
          IsGlobalMinMatching (fun x y : S ↦ w x.1 y.1) (restrictMatching M S hS) := Iff.rfl

/-! ### Euclidean matchings and the infimum ratio `μ_k` -/

/-- Euclidean distance weight on a finite planar point set `P : Finset Plane`. -/
noncomputable def euclideanWeight (P : Finset Plane) (p q : P) : ℝ :=
  dist p.1 q.1

theorem euclideanWeight_eq (P : Finset Plane) (p q : P) :
    euclideanWeight P p q = dist p.1 q.1 := by rfl

theorem euclideanWeight_symm (P : Finset Plane) (p q : P) :
    euclideanWeight P p q = euclideanWeight P q p :=
  dist_comm p.1 q.1

theorem euclideanWeight_nonneg (P : Finset Plane) (p q : P) :
    0 ≤ euclideanWeight P p q :=
  dist_nonneg

/-- Total Euclidean length `w(M)` of a perfect matching `M` on a finite planar point set `P`. -/
noncomputable def euclideanMatchingWeight {P : Finset Plane}
    (M : TauCeti.PerfectMatching P) : ℝ :=
  matchingWeight (euclideanWeight P) M

theorem euclideanMatchingWeight_eq {P : Finset Plane} (M : TauCeti.PerfectMatching P) :
    euclideanMatchingWeight M = matchingWeight (euclideanWeight P) M := by rfl

theorem euclideanMatchingWeight_nonneg {P : Finset Plane}
    (M : TauCeti.PerfectMatching P) : 0 ≤ euclideanMatchingWeight M :=
  matchingWeight_nonneg (euclideanWeight_nonneg P) M

/-- Every perfect matching on a nonempty finite planar point set has strictly positive total
Euclidean length. -/
theorem euclideanMatchingWeight_pos {P : Finset Plane} (hP : P.Nonempty)
    (M : TauCeti.PerfectMatching P) : 0 < euclideanMatchingWeight M := by
  obtain ⟨p, hp⟩ := hP
  have hpos : 0 < euclideanWeight P ⟨p, hp⟩ (M.val ⟨p, hp⟩) := by
    rw [euclideanWeight, dist_pos]
    intro h
    exact M.apply_ne ⟨p, hp⟩ (Subtype.ext h.symm)
  rw [euclideanMatchingWeight, matchingWeight]
  have hsum : 0 < ∑ v : P, euclideanWeight P v (M.val v) :=
    Finset.sum_pos' (fun v _ ↦ euclideanWeight_nonneg P v (M.val v))
      ⟨⟨p, hp⟩, Finset.mem_univ _, hpos⟩
  positivity

/-- Every finite planar point set that admits a perfect matching admits a global maximum-length
perfect matching. -/
theorem exists_globalMaxMatching {V : Type*} [Fintype V] (w : V → V → ℝ)
    (hM : Nonempty (TauCeti.PerfectMatching V)) :
    ∃ Mstar : TauCeti.PerfectMatching V, IsGlobalMaxMatching w Mstar := by
  classical
  have hne : (Finset.univ : Finset (TauCeti.PerfectMatching V)).Nonempty := by
    obtain ⟨M⟩ := hM
    exact ⟨M, Finset.mem_univ M⟩
  obtain ⟨Mstar, _, hmax⟩ := Finset.exists_max_image Finset.univ (matchingWeight w) hne
  exact ⟨Mstar, fun M' ↦ hmax M' (Finset.mem_univ M')⟩

/-- Every finite planar point set that admits a perfect matching admits a global minimum-length
perfect matching. -/
theorem exists_globalMinMatching {V : Type*} [Fintype V] (w : V → V → ℝ)
    (hM : Nonempty (TauCeti.PerfectMatching V)) :
    ∃ Mstar : TauCeti.PerfectMatching V, IsGlobalMinMatching w Mstar := by
  classical
  have hne : (Finset.univ : Finset (TauCeti.PerfectMatching V)).Nonempty := by
    obtain ⟨M⟩ := hM
    exact ⟨M, Finset.mem_univ M⟩
  obtain ⟨Mstar, _, hmin⟩ := Finset.exists_min_image Finset.univ (matchingWeight w) hne
  exact ⟨Mstar, fun M' ↦ hmin M' (Finset.mem_univ M')⟩

/-- Set of achieved ratios `w(M) / w(M*)` for `k`-local maximum Euclidean matchings `M` and
global maximum Euclidean matchings `M*` over all finite planar point sets `P` (with `P.Nonempty`
so `w(M*) > 0`). -/
def kLocalRatioSet (k : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (P : Finset Plane) (M Mstar : TauCeti.PerfectMatching P),
      P.Nonempty ∧
      IsKLocalMaxMatching (euclideanWeight P) k M ∧
      IsGlobalMaxMatching (euclideanWeight P) Mstar ∧
      r = euclideanMatchingWeight M / euclideanMatchingWeight Mstar }

/-- The infimum ratio `μ_k` of the length of any `k`-local maximum matching to the length of
any global maximum matching, over all finite point sets in the Euclidean plane. -/
noncomputable def muRatio (k : ℕ) : ℝ :=
  sInf (kLocalRatioSet k)

theorem kLocalRatioSet_bddBelow (k : ℕ) : BddBelow (kLocalRatioSet k) := by
  refine ⟨0, ?_⟩
  rintro r ⟨P, M, Mstar, _, _, _, rfl⟩
  exact div_nonneg (euclideanMatchingWeight_nonneg M) (euclideanMatchingWeight_nonneg Mstar)

theorem kLocalRatioSet_nonempty {k : ℕ} (hk : 1 ≤ k) : (kLocalRatioSet k).Nonempty := by
  classical
  let pts : Fin (2 * k) → Plane := fun i ↦ mkPt (i.1 : ℝ) 0
  have hinj : Function.Injective pts := by
    intro i j h
    have h0 := (mkPt_inj h).1
    exact Fin.ext (Nat.cast_injective h0)
  let P : Finset Plane := Finset.univ.image pts
  have hPcard : P.card = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, hPcard]
    omega
  let e : Fin (2 * k) ≃ P :=
    Equiv.ofBijective (fun i ↦ ⟨pts i, Finset.mem_image_of_mem pts (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i, rfl⟩⟩
  let swapFin : Fin (2 * k) → Fin (2 * k) := fun i ↦
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  have hinvFin : Function.Involutive swapFin := by
    intro i
    ext
    dsimp [swapFin]
    split_ifs <;> omega
  have hneFin : ∀ i, swapFin i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp [swapFin] at hv
    split_ifs at hv <;> omega
  let M0 : TauCeti.PerfectMatching P :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ e (swapFin (e.symm p)))
      (fun p ↦ by simp [hinvFin (e.symm p)])
      (fun p h ↦ hneFin (e.symm p) (e.injective (by simpa using h)))
  obtain ⟨Mstar, hMstar⟩ := exists_globalMaxMatching (euclideanWeight P) ⟨M0⟩
  have hKloc : IsKLocalMaxMatching (euclideanWeight P) k Mstar := by
    refine ⟨by simpa [Fintype.card_coe] using hPcard.ge, fun S hS hScard N ↦ ?_⟩
    have hle := hMstar (spliceMatching Mstar S hS N)
    have hdiff := matchingWeight_splice (euclideanWeight P) Mstar S hS N
    linarith
  exact ⟨euclideanMatchingWeight Mstar / euclideanMatchingWeight Mstar,
    P, Mstar, Mstar, hPne, hKloc, hMstar, rfl⟩

/-- If every `k`-local maximum matching on a finite planar point set has length at least
`c * w(M*)`, then `c ≤ μ_k`. -/
theorem le_muRatio_of_forall {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ (P : Finset Plane) (M Mstar : TauCeti.PerfectMatching P),
      IsKLocalMaxMatching (euclideanWeight P) k M →
      IsGlobalMaxMatching (euclideanWeight P) Mstar →
      c * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M) :
    c ≤ muRatio k := by
  refine le_csInf (kLocalRatioSet_nonempty hk) ?_
  rintro r ⟨P, M, Mstar, hPne, hM, hMstar, rfl⟩
  rw [le_div_iff₀ (euclideanMatchingWeight_pos hPne Mstar)]
  exact h P M Mstar hM hMstar

/-- A single `k`-local maximum matching `M` and alternative matching `M'` with
`w(M) < c * w(M')` certify the strict upper bound `μ_k < c`. -/
theorem muRatio_lt_of_witness {k : ℕ} {c : ℝ} {P : Finset Plane} (hPne : P.Nonempty)
    (M M' : TauCeti.PerfectMatching P)
    (hM : IsKLocalMaxMatching (euclideanWeight P) k M)
    (hlt : euclideanMatchingWeight M < c * euclideanMatchingWeight M')
    (hc : 0 ≤ c) :
    muRatio k < c := by
  obtain ⟨Mstar, hMstar⟩ := exists_globalMaxMatching (euclideanWeight P) ⟨M⟩
  have hMstar_pos : 0 < euclideanMatchingWeight Mstar := euclideanMatchingWeight_pos hPne Mstar
  have hle : euclideanMatchingWeight M' ≤ euclideanMatchingWeight Mstar := hMstar M'
  have hlt_star : euclideanMatchingWeight M < c * euclideanMatchingWeight Mstar :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hle hc)
  have hmem : euclideanMatchingWeight M / euclideanMatchingWeight Mstar ∈ kLocalRatioSet k :=
    ⟨P, M, Mstar, hPne, hM, hMstar, rfl⟩
  exact lt_of_le_of_lt (csInf_le (kLocalRatioSet_bddBelow k) hmem)
    ((div_lt_iff₀ hMstar_pos).mpr hlt_star)

/-! ### Diametral disks, Fingerhut ellipses, and crossing segments -/

/-- The closed diametral disk with diameter `ab`. -/
noncomputable def diametralDisk (a b : Plane) : Set Plane :=
  Metric.closedBall (midpoint ℝ a b) (dist a b / 2)

theorem diametralDisk_eq (a b : Plane) :
    diametralDisk a b = Metric.closedBall (midpoint ℝ a b) (dist a b / 2) := by rfl

theorem convex_diametralDisk (a b : Plane) : Convex ℝ (diametralDisk a b) :=
  convex_closedBall _ _

theorem diametralDisk_comm (a b : Plane) : diametralDisk a b = diametralDisk b a := by
  simp [diametralDisk, midpoint_comm, dist_comm]

/-- A point `x` lies in the closed diametral disk of `ab` iff `inner ℝ (x - a) (x - b) ≤ 0`. -/
theorem mem_diametralDisk_iff_inner_nonpos (a b x : Plane) :
    x ∈ diametralDisk a b ↔ inner ℝ (x - a) (x - b) ≤ 0 := by
  rw [diametralDisk, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm]
  have hmid : x - midpoint ℝ a b = (1 / 2 : ℝ) • ((x - a) + (x - b)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hab : a - b = (x - b) - (x - a) := by abel
  have hsq : ‖x - midpoint ℝ a b‖ ≤ ‖a - b‖ / 2 ↔
      ‖x - midpoint ℝ a b‖ ^ 2 ≤ (‖a - b‖ / 2) ^ 2 := by
    constructor
    · intro h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h
      have h1 : 0 ≤ ‖a - b‖ / 2 := by positivity
      nlinarith [norm_nonneg (x - midpoint ℝ a b)]
  rw [hsq, hmid, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, div_pow, hab]
  rw [norm_add_sq_real (x - a) (x - b), norm_sub_sq_real (x - b) (x - a),
    real_inner_comm (x - b) (x - a)]
  constructor <;> intro h <;> linarith

theorem left_mem_diametralDisk (a b : Plane) : a ∈ diametralDisk a b := by
  rw [mem_diametralDisk_iff_inner_nonpos]
  simp

theorem right_mem_diametralDisk (a b : Plane) : b ∈ diametralDisk a b := by
  rw [mem_diametralDisk_iff_inner_nonpos]
  simp

/-- The closed Fingerhut ellipse with foci `a, b` and eccentricity `√3 / 2`
(i.e. `{x | dist x a + dist x b ≤ (2 / √3) * dist a b}`). -/
noncomputable def fingerhutEllipse (a b : Plane) : Set Plane :=
  { x : Plane | dist x a + dist x b ≤ (2 / Real.sqrt 3) * dist a b }

theorem mem_fingerhutEllipse_iff (a b x : Plane) :
    x ∈ fingerhutEllipse a b ↔ dist x a + dist x b ≤ (2 / Real.sqrt 3) * dist a b :=
  Iff.rfl

theorem fingerhutEllipse_comm (a b : Plane) : fingerhutEllipse a b = fingerhutEllipse b a := by
  ext x
  simp [fingerhutEllipse, add_comm, dist_comm]

theorem convex_fingerhutEllipse (a b : Plane) : Convex ℝ (fingerhutEllipse a b) := by
  intro x hx y hy s t hs ht hst
  change dist (s • x + t • y) a + dist (s • x + t • y) b ≤ (2 / Real.sqrt 3) * dist a b
  have hdist : ∀ p : Plane, dist (s • x + t • y) p ≤ s * dist x p + t * dist y p := fun p ↦ by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hrew : s • x + t • y - p = s • (x - p) + t • (y - p) := by
      have h1 : p = (s + t) • p := by rw [hst, one_smul]
      conv_lhs => rw [h1, add_smul]
      module
    rw [hrew]
    calc ‖s • (x - p) + t • (y - p)‖
        ≤ ‖s • (x - p)‖ + ‖t • (y - p)‖ := norm_add_le _ _
      _ = s * ‖x - p‖ + t * ‖y - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have hx' : dist x a + dist x b ≤ (2 / Real.sqrt 3) * dist a b := hx
  have hy' : dist y a + dist y b ≤ (2 / Real.sqrt 3) * dist a b := hy
  have h1 := hdist a
  have h2 := hdist b
  have hcomb : s * (dist x a + dist x b) + t * (dist y a + dist y b) ≤
      (s + t) * ((2 / Real.sqrt 3) * dist a b) := by
    nlinarith
  rw [hst, one_mul] at hcomb
  linarith

/-- Two segments `ab` and `cd` **cross** if their open line segments intersect. -/
def SegmentsCross (a b c d : Plane) : Prop :=
  (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty

theorem segmentsCross_iff {a b c d : Plane} :
    SegmentsCross a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := Iff.rfl

theorem segmentsCross_symm {a b c d : Plane} (h : SegmentsCross a b c d) :
    SegmentsCross c d a b := by
  rwa [SegmentsCross, Set.inter_comm]

theorem segmentsCross_comm_left {a b c d : Plane} (h : SegmentsCross a b c d) :
    SegmentsCross b a c d := by
  rwa [SegmentsCross, openSegment_symm]

theorem segmentsCross_comm_right {a b c d : Plane} (h : SegmentsCross a b c d) :
    SegmentsCross a b d c := by
  rw [SegmentsCross, openSegment_symm ℝ d c]
  exact h

/-- A finite planar point set `P` is in **general position** if no three distinct points of `P`
are collinear. -/
def InGeneralPosition (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane)

theorem inGeneralPosition_iff {P : Finset Plane} :
    InGeneralPosition P ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set Plane) := Iff.rfl

/-- A perfect matching `M` on `P` is **pairwise crossing** if every two distinct edges of `M`
cross each other. -/
def IsPairwiseCrossingMatching {P : Finset Plane} (M : TauCeti.PerfectMatching P) : Prop :=
  ∀ u v : P, v ≠ u → v ≠ M.val u → SegmentsCross u.1 (M.val u).1 v.1 (M.val v).1

theorem isPairwiseCrossingMatching_iff {P : Finset Plane} {M : TauCeti.PerfectMatching P} :
    IsPairwiseCrossingMatching M ↔
      ∀ u v : P, v ≠ u → v ≠ M.val u → SegmentsCross u.1 (M.val u).1 v.1 (M.val v).1 := Iff.rfl

end Papers.arxiv_2405_20424
