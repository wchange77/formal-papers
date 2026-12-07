module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Ashiqur Rahman, Raymond A. Yeh, "Group
   Downsampling with Equivariant Anti-aliasing", arXiv:2504.17258 (v1),
   https://arxiv.org/abs/2504.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.PrimeFin

/-!
# Cayley Digraph Group Subsampling and Compliance Algorithms

Formalization under standard Lean axioms of Cayley digraph subsampling from
*Group Downsampling with Equivariant Anti-aliasing* (`arXiv:2504.17258v1`).

## Main declarations
- Generating sets: `IsGeneratingSet`, `IsMinimalGeneratingSet`, `IsNonRedundantPower`.
- Digraph & BFS: `subsampledGenSet`, `subsampledGenFinset`, `subsampledCayleyDigraph`,
  `uniformSubsampleSet`, `cayleyBfsStep`, `cayleyBfsReachable`.
- Subgroup & properness: `uniformSubsampleSubgroup`, `excludedPowers`, `cosetProducts`,
  `uniformSubsampleSubgroup_lt_top`, `uniformSubsampleSubgroup_lt_closure`.
- Algorithms: `elemOrder`, `checkCompliance`, `factorizeDesc`, `selectCompliant`,
  `generalSubsampleStep`, `generalSubsampleWith`, `generalSubsampleMax`, `generalSubsampleMin`.

## Source correspondence
- `src/prelim.tex:37`: generating set, minimal generating set, and non-redundant power.
- `figs/alg_fig.tex`, `src/method.tex:48`: Algorithm 1.
- `src/method.tex:81-97`, `src/supp.tex:196-226`: Lemmas 1–2.
- `src/method.tex:111-113`, `src/supp.tex:229-276`: Claim 1.
- `figs/compilance_check.tex`: Algorithm 2 (`checkCompliance`).
- `figs/general_subsampling_alg.tex`,
  `src/method.tex:161`: Algorithm 3 (`generalSubsampleMax`, `generalSubsampleMin`).

## Formalization Notes
`src/method.tex:161` selects the compliant generator of maximum order (`generalSubsampleMax`),
whereas `figs/general_subsampling_alg.tex:17` writes `O[j] < O[index]` (`generalSubsampleMin`).
Both variants satisfy proper-subgroup soundness.
-/

public section

namespace Papers.arxiv_2504_17258

open Relation

/-! ### 1. Generating sets and non-redundancy -/

section GeneratingSets

/-- `S` generates `G` when `Subgroup.closure S = ⊤`. -/
def IsGeneratingSet {G : Type*} [Group G] (S : Set G) : Prop := Subgroup.closure S = ⊤

theorem isGeneratingSet_def {G : Type*} [Group G] (S : Set G) :
    IsGeneratingSet S = (Subgroup.closure S = ⊤) := by rfl

@[simp] theorem isGeneratingSet_iff {G : Type*} [Group G] (S : Set G) :
    IsGeneratingSet S ↔ Subgroup.closure S = ⊤ := by rfl

/-- For finite `G`, `IsGeneratingSet S ↔ Submonoid.closure S = ⊤`. -/
theorem isGeneratingSet_iff_submonoid_closure_eq_top {G : Type*} [Group G] [Finite G]
    (S : Set G) : IsGeneratingSet S ↔ Submonoid.closure S = ⊤ := by
  rw [isGeneratingSet_iff, ← Subgroup.toSubmonoid_inj, Subgroup.closure_toSubmonoid_of_finite,
    Subgroup.top_toSubmonoid]

/-- `S` is a minimal generating set if it generates `G` and every `S \ {s}` (`s ∈ S`) fails. -/
def IsMinimalGeneratingSet {G : Type*} [Group G] (S : Set G) : Prop :=
  IsGeneratingSet S ∧ ∀ s ∈ S, ¬ IsGeneratingSet (S \ {s})

theorem isMinimalGeneratingSet_def {G : Type*} [Group G] (S : Set G) :
    IsMinimalGeneratingSet S =
      (IsGeneratingSet S ∧ ∀ s ∈ S, ¬ IsGeneratingSet (S \ {s})) := by rfl

@[simp] theorem isMinimalGeneratingSet_iff {G : Type*} [Group G] (S : Set G) :
    IsMinimalGeneratingSet S ↔
      Subgroup.closure S = ⊤ ∧ ∀ s ∈ S, Subgroup.closure (S \ {s}) ≠ ⊤ := by rfl

/-- `s ^ k` is non-redundant relative to `S` if `s ^ k ≠ 1` implies
`s ^ k ∉ Submonoid.closure (S \ {s})`. -/
def IsNonRedundantPower {G : Type*} [Group G] (S : Set G) (s : G) (k : ℕ) : Prop :=
  s ^ k ≠ 1 → s ^ k ∉ Submonoid.closure (S \ {s})

theorem isNonRedundantPower_def {G : Type*} [Group G] (S : Set G) (s : G) (k : ℕ) :
    IsNonRedundantPower S s k = (s ^ k ≠ 1 → s ^ k ∉ Submonoid.closure (S \ {s})) := by rfl

@[simp] theorem isNonRedundantPower_iff {G : Type*} [Group G] (S : Set G) (s : G) (k : ℕ) :
    IsNonRedundantPower S s k ↔ (s ^ k ≠ 1 → s ^ k ∉ Submonoid.closure (S \ {s})) := by rfl

/-- Finite-group subgroup form of `IsNonRedundantPower`. -/
theorem isNonRedundantPower_iff_notMem_subgroup {G : Type*} [Group G] [Finite G]
    (S : Set G) (s : G) (k : ℕ) :
    IsNonRedundantPower S s k ↔ (s ^ k ≠ 1 → s ^ k ∉ Subgroup.closure (S \ {s})) := by
  have hmem : s ^ k ∈ Submonoid.closure (S \ {s}) ↔ s ^ k ∈ Subgroup.closure (S \ {s}) := by
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite]
  simp only [isNonRedundantPower_iff, hmem]

end GeneratingSets

/-! ### 2. Cayley digraph modification and BFS reachability -/

section SubsamplingDigraph

/-- The modified generating set `insert (s ^ R) (S \ {s})`. -/
def subsampledGenSet {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ) : Set G :=
  insert (s ^ R) (S \ {s})

theorem subsampledGenSet_def {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ) :
    subsampledGenSet S s R = insert (s ^ R) (S \ {s}) := by rfl

@[simp] theorem mem_subsampledGenSet_iff {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ)
    (x : G) : x ∈ subsampledGenSet S s R ↔ x = s ^ R ∨ (x ∈ S ∧ x ≠ s) := by rfl

/-- Computable finset counterpart `insert (s ^ R) (S.erase s)`. -/
def subsampledGenFinset {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : Finset G := insert (s ^ R) (S.erase s)

theorem subsampledGenFinset_def {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) :
    subsampledGenFinset S s R = insert (s ^ R) (S.erase s) := by rfl

@[simp] theorem coe_subsampledGenFinset {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) :
    (subsampledGenFinset S s R : Set G) = subsampledGenSet (S : Set G) s R := by
  simp [subsampledGenFinset_def, subsampledGenSet_def]

/-- The Cayley digraph of `G` with connection set `subsampledGenSet S s R`. -/
def subsampledCayleyDigraph (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ) : Digraph G :=
  Digraph.cayley G (subsampledGenSet S s R)

theorem subsampledCayleyDigraph_def (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ) :
    subsampledCayleyDigraph G S s R = Digraph.cayley G (subsampledGenSet S s R) := by rfl

@[simp] theorem subsampledCayleyDigraph_adj (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ)
    (u v : G) :
    (subsampledCayleyDigraph G S s R).Adj u v ↔ u⁻¹ * v ∈ subsampledGenSet S s R := by rfl

/-- Arc-modification identity expressing `subsampledCayleyDigraph` by removing `s`-arcs and
adding `s ^ R`-arcs. -/
theorem subsampledCayleyDigraph_eq_arcMod (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ) :
    subsampledCayleyDigraph G S s R =
      (Digraph.cayley G S \ Digraph.ofArcSet {(v, v * s) | v : G}) ⊔
        Digraph.ofArcSet {(v, v * s ^ R) | v : G} := by
  ext u w
  simp only [subsampledCayleyDigraph_adj, mem_subsampledGenSet_iff, Digraph.sup_adj,
    Digraph.sdiff_adj, Digraph.cayley_adj, Digraph.ofArcSet_adj]
  have hmem (a : G) : (u, w) ∈ {(v, v * a) | v : G} ↔ u⁻¹ * w = a :=
    ⟨by rintro ⟨v, hv⟩; rw [Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩; simp,
      fun h ↦ ⟨u, by simp [← h]⟩⟩
  rw [hmem s, hmem (s ^ R), or_comm]

/-- Vertices reachable from `1` along directed walks in `subsampledCayleyDigraph G S s R`. -/
def uniformSubsampleSet (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ) : Set G :=
  {v : G | ReflTransGen (subsampledCayleyDigraph G S s R).Adj 1 v}

theorem uniformSubsampleSet_def (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ) :
    uniformSubsampleSet G S s R =
      {v : G | ReflTransGen (subsampledCayleyDigraph G S s R).Adj 1 v} := by rfl

@[simp] theorem mem_uniformSubsampleSet_iff (G : Type*) [Group G] (S : Set G) (s : G) (R : ℕ)
    (v : G) : v ∈ uniformSubsampleSet G S s R ↔
      ReflTransGen (subsampledCayleyDigraph G S s R).Adj 1 v := by rfl

/-- Single BFS layer expansion step maintaining `(visited, frontier)`. -/
def cayleyBfsStep {G : Type*} [Group G] [DecidableEq G] (gens : Finset G)
    (st : Finset G × Finset G) : Finset G × Finset G :=
  if st.2 = ∅ then st
  else let next := (st.2.biUnion fun u ↦ gens.image (u * ·)) \ st.1; (st.1 ∪ next, next)

theorem cayleyBfsStep_def {G : Type*} [Group G] [DecidableEq G] (gens : Finset G)
    (st : Finset G × Finset G) : cayleyBfsStep gens st =
      if st.2 = ∅ then st else
        let next := (st.2.biUnion fun u ↦ gens.image (u * ·)) \ st.1; (st.1 ∪ next, next) := by
  rfl

/-- Computable BFS reachability from `1` iterated `Fintype.card G` times. -/
def cayleyBfsReachable (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : Finset G :=
  ((cayleyBfsStep (subsampledGenFinset S s R))^[Fintype.card G] ({1}, {1})).1

theorem cayleyBfsReachable_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : cayleyBfsReachable G S s R =
      ((cayleyBfsStep (subsampledGenFinset S s R))^[Fintype.card G] ({1}, {1})).1 := by rfl

private lemma cayleyBfsStep_iterate_inv (G : Type*) [Group G] [DecidableEq G]
    (S : Finset G) (s : G) (R k : ℕ) :
    let st := (cayleyBfsStep (subsampledGenFinset S s R))^[k] ({1}, {1})
    (1 : G) ∈ st.1 ∧ st.2 ⊆ st.1 ∧
      (∀ v ∈ st.1, ReflTransGen (subsampledCayleyDigraph G (S : Set G) s R).Adj 1 v) ∧
      (∀ u ∈ st.1 \ st.2, ∀ g ∈ subsampledGenFinset S s R, u * g ∈ st.1) ∧
      (st.2 = ∅ ∨ k + 1 ≤ st.1.card) := by
  let gens := subsampledGenFinset S s R
  induction k with
  | zero =>
    refine ⟨Finset.mem_singleton_self 1, Finset.Subset.refl _,
      fun v hv ↦ by rw [Finset.mem_singleton.mp hv], fun _ hu ↦ by simp at hu, Or.inr (by simp)⟩
  | succ k ih =>
    rcases ih with ⟨h1, hsub, hreach, hclosed, hterm⟩
    simp only [Function.iterate_succ_apply']; rw [cayleyBfsStep_def]; split_ifs with hfront
    · exact ⟨h1, hsub, hreach, hclosed, Or.inl hfront⟩
    · set st := (cayleyBfsStep gens)^[k] ({1}, {1})
      set next := (st.2.biUnion fun u ↦ gens.image (u * ·)) \ st.1
      refine ⟨Finset.mem_union_left _ h1, Finset.subset_union_right, ?_, ?_, ?_⟩
      · intro v hv; rcases Finset.mem_union.mp hv with hv | hv
        · exact hreach v hv
        · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hvu
          refine (hreach u (hsub hu)).tail ?_
          rw [subsampledCayleyDigraph_adj, inv_mul_cancel_left, ← coe_subsampledGenFinset]
          exact Finset.mem_coe.mpr hg
      · intro u hu g hg; rcases Finset.mem_sdiff.mp hu with ⟨huU, huN⟩
        have hu1 : u ∈ st.1 := (Finset.mem_union.mp huU).resolve_right huN
        by_cases huf : u ∈ st.2
        · by_cases hvis : u * g ∈ st.1
          · exact Finset.mem_union_left _ hvis
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨u, huf, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩, hvis⟩)
        · exact Finset.mem_union_left _ (hclosed u (Finset.mem_sdiff.mpr ⟨hu1, huf⟩) g hg)
      · by_cases hnext : next = ∅
        · exact Or.inl hnext
        · right
          have hdisj : Disjoint st.1 next :=
            Finset.disjoint_right.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2
          have hpos := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hnext)
          have hcard := hterm.resolve_left hfront
          rw [Finset.card_union_of_disjoint hdisj]; omega

/-- Correctness of finite-group BFS reachability. -/
theorem mem_cayleyBfsReachable_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) (v : G) :
    v ∈ cayleyBfsReachable G S s R ↔ v ∈ uniformSubsampleSet G (S : Set G) s R := by
  rw [cayleyBfsReachable_def, mem_uniformSubsampleSet_iff]
  obtain ⟨h1, _, hreach, hclosed, hterm⟩ := cayleyBfsStep_iterate_inv G S s R (Fintype.card G)
  set st := (cayleyBfsStep (subsampledGenFinset S s R))^[Fintype.card G] ({1}, {1})
  have hfront : st.2 = ∅ :=
    hterm.elim id fun h ↦ absurd (le_trans h (Finset.card_le_univ st.1)) (by omega)
  have hcl : ∀ u ∈ st.1, ∀ g ∈ subsampledGenFinset S s R, u * g ∈ st.1 :=
    fun u hu g hg ↦ hclosed u (by rw [hfront, Finset.sdiff_empty]; exact hu) g hg
  refine ⟨hreach v, fun h ↦ ?_⟩
  induction h with
  | refl => exact h1
  | @tail x y _ hxy ih =>
    rw [subsampledCayleyDigraph_adj, ← coe_subsampledGenFinset, Finset.mem_coe] at hxy
    simpa [mul_inv_cancel_left] using hcl x ih (x⁻¹ * y) hxy

@[simp] theorem coe_cayleyBfsReachable (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) :
    (cayleyBfsReachable G S s R : Set G) = uniformSubsampleSet G (S : Set G) s R := by
  ext v; exact mem_cayleyBfsReachable_iff S s R v

end SubsamplingDigraph

/-! ### 3. Submonoid coverage and inverse closure -/

section CoverageAndInverse

/-- `v ∈ uniformSubsampleSet G S s R` iff `v ∈ Submonoid.closure (subsampledGenSet S s R)`. -/
theorem mem_uniformSubsampleSet_iff_mem_submonoid {G : Type*} [Group G]
    (S : Set G) (s : G) (R : ℕ) (v : G) :
    v ∈ uniformSubsampleSet G S s R ↔ v ∈ Submonoid.closure (subsampledGenSet S s R) := by
  rw [mem_uniformSubsampleSet_iff]
  constructor
  · intro h; induction h with
    | refl => exact one_mem _
    | @tail x y _ hxy ih =>
      have hy := Submonoid.subset_closure ((subsampledCayleyDigraph_adj G S s R x y).mp hxy)
      simpa [mul_inv_cancel_left] using mul_mem ih hy
  · intro hv; induction hv using Submonoid.closure_induction_right with
    | one => exact .refl
    | mul_right a _ b hb ih =>
      exact ih.tail (by rw [subsampledCayleyDigraph_adj, inv_mul_cancel_left]; exact hb)

/-- List-product characterization of `uniformSubsampleSet`. -/
theorem mem_uniformSubsampleSet_iff_exists_list_prod {G : Type*} [Group G]
    (S : Set G) (s : G) (R : ℕ) (v : G) :
    v ∈ uniformSubsampleSet G S s R ↔
      ∃ L : List G, (∀ x ∈ L, x ∈ subsampledGenSet S s R) ∧ L.prod = v := by
  rw [mem_uniformSubsampleSet_iff_mem_submonoid]
  exact ⟨Submonoid.exists_list_of_mem_closure, fun ⟨L, hL, hprod⟩ ↦
    hprod ▸ Submonoid.list_prod_mem _ fun x hx ↦ Submonoid.subset_closure (hL x hx)⟩

/-- Finite-order inverse identity `a ^ (orderOf a - 1) = a⁻¹`. -/
theorem pow_orderOf_sub_one_eq_inv {G : Type*} [Group G] [Finite G] (a : G) :
    a ^ (orderOf a - 1) = a⁻¹ := by
  have hmul : a * a ^ (orderOf a - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
  exact (mul_eq_one_iff_inv_eq.mp hmul).symm

/-- In finite `G`, `a ∈ subsampledGenSet S s R` implies `a⁻¹ ∈ uniformSubsampleSet G S s R`. -/
theorem inv_mem_uniformSubsampleSet_of_mem_subsampledGenSet {G : Type*} [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) {a : G} (ha : a ∈ subsampledGenSet S s R) :
    a⁻¹ ∈ uniformSubsampleSet G S s R := by
  rw [mem_uniformSubsampleSet_iff_mem_submonoid, ← pow_orderOf_sub_one_eq_inv]
  exact pow_mem (Submonoid.subset_closure ha) _

end CoverageAndInverse

/-! ### 4. Subgroup structure and properness -/

section SubgroupProperness

private lemma list_prod_map_inv_reverse {G : Type*} [Group G] (L : List G) :
    (L.map Inv.inv).reverse.prod = L.prod⁻¹ := by
  induction L with | nil => simp | cons _ _ ih => simp [List.prod_append, ih, mul_inv_rev]

/-- `uniformSubsampleSet G S s R` packaged as a `Subgroup G` for finite `G`. -/
def uniformSubsampleSubgroup (G : Type*) [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) : Subgroup G where
  carrier := uniformSubsampleSet G S s R
  one_mem' := .refl
  mul_mem' {a b} ha hb := by
    rw [mem_uniformSubsampleSet_iff_mem_submonoid] at ha hb ⊢; exact mul_mem ha hb
  inv_mem' {a} ha := by
    rw [mem_uniformSubsampleSet_iff_exists_list_prod] at ha; rcases ha with ⟨L, hL, rfl⟩
    rw [mem_uniformSubsampleSet_iff_mem_submonoid, ← list_prod_map_inv_reverse]
    refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
    rw [List.mem_reverse, List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
    exact (mem_uniformSubsampleSet_iff_mem_submonoid S s R y⁻¹).mp
      (inv_mem_uniformSubsampleSet_of_mem_subsampledGenSet S s R (hL y hy))

theorem coe_uniformSubsampleSubgroup (G : Type*) [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) :
    (uniformSubsampleSubgroup G S s R : Set G) = uniformSubsampleSet G S s R := by rfl

@[simp] theorem mem_uniformSubsampleSubgroup_iff (G : Type*) [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) (v : G) :
    v ∈ uniformSubsampleSubgroup G S s R ↔ v ∈ uniformSubsampleSet G S s R := by rfl

/-- `uniformSubsampleSubgroup G S s R = Subgroup.closure (subsampledGenSet S s R)`. -/
theorem uniformSubsampleSubgroup_eq_closure (G : Type*) [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) :
    uniformSubsampleSubgroup G S s R = Subgroup.closure (subsampledGenSet S s R) := by
  ext v; rw [mem_uniformSubsampleSubgroup_iff, mem_uniformSubsampleSet_iff_mem_submonoid,
    ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite]

/-- If `s ∈ S`, `uniformSubsampleSubgroup G S s R ≤ Subgroup.closure S`. -/
theorem uniformSubsampleSubgroup_le_closure {G : Type*} [Group G] [Finite G]
    {S : Set G} {s : G} (hs : s ∈ S) (R : ℕ) :
    uniformSubsampleSubgroup G S s R ≤ Subgroup.closure S := by
  rw [uniformSubsampleSubgroup_eq_closure, Subgroup.closure_le]
  intro x hx; rcases (mem_subsampledGenSet_iff S s R x).mp hx with rfl | ⟨hxS, _⟩
  · exact pow_mem (Subgroup.subset_closure hs) R
  · exact Subgroup.subset_closure hxS

/-- Excluded positive powers `{s ^ k | 0 < k ∧ ¬ (R ∣ k)}`. -/
def excludedPowers {G : Type*} [Group G] (s : G) (R : ℕ) : Set G :=
  {x : G | ∃ k : ℕ, 0 < k ∧ ¬ (R ∣ k) ∧ x = s ^ k}

theorem excludedPowers_def {G : Type*} [Group G] (s : G) (R : ℕ) :
    excludedPowers s R = {x : G | ∃ k : ℕ, 0 < k ∧ ¬ (R ∣ k) ∧ x = s ^ k} := by rfl

@[simp] theorem mem_excludedPowers_iff {G : Type*} [Group G] (s : G) (R : ℕ) (x : G) :
    x ∈ excludedPowers s R ↔ ∃ k : ℕ, 0 < k ∧ ¬ (R ∣ k) ∧ x = s ^ k := by rfl

/-- Products of left coset elements `s ^ (n * R) * q` with `q ∈ Subgroup.closure (S \ {s})`. -/
def cosetProducts {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ) : Set G :=
  Submonoid.closure {x : G | ∃ n : ℕ, ∃ q ∈ Subgroup.closure (S \ {s}), x = s ^ (n * R) * q}

theorem cosetProducts_def {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ) : cosetProducts S s R =
    Submonoid.closure {x : G | ∃ n : ℕ, ∃ q ∈ Subgroup.closure (S \ {s}), x = s ^ (n * R) * q} :=
  by rfl

/-- `1 ∈ cosetProducts S s R`. -/
theorem one_mem_cosetProducts {G : Type*} [Group G] (S : Set G) (s : G) (R : ℕ) :
    (1 : G) ∈ cosetProducts S s R := by rw [cosetProducts_def]; exact one_mem _

/-- Every element of `uniformSubsampleSet G S s R` belongs to `cosetProducts S s R`. -/
theorem uniformSubsampleSet_subset_cosetProducts {G : Type*} [Group G]
    (S : Set G) (s : G) (R : ℕ) : uniformSubsampleSet G S s R ⊆ cosetProducts S s R := by
  intro v hv; rw [mem_uniformSubsampleSet_iff_mem_submonoid] at hv
  rw [cosetProducts_def, SetLike.mem_coe]; refine Submonoid.closure_mono ?_ hv
  intro x hx; rcases (mem_subsampledGenSet_iff S s R x).mp hx with rfl | ⟨hxS, hne⟩
  · exact ⟨1, 1, one_mem _, by simp⟩
  · exact ⟨0, x, Subgroup.subset_closure ⟨hxS, hne⟩, by simp⟩

/-- In finite `G`, `uniformSubsampleSet G S s R = cosetProducts S s R`. -/
theorem uniformSubsampleSet_eq_cosetProducts {G : Type*} [Group G] [Finite G]
    (S : Set G) (s : G) (R : ℕ) : uniformSubsampleSet G S s R = cosetProducts S s R := by
  refine Set.Subset.antisymm (uniformSubsampleSet_subset_cosetProducts S s R) fun v hv ↦ ?_
  rw [cosetProducts_def, SetLike.mem_coe] at hv
  rw [mem_uniformSubsampleSet_iff_mem_submonoid]; refine Submonoid.closure_le.mpr ?_ hv
  rintro x ⟨n, q, hq, rfl⟩
  have hpow : s ^ (n * R) ∈ Submonoid.closure (subsampledGenSet S s R) := by
    rw [mul_comm, pow_mul]; exact pow_mem (Submonoid.subset_closure (Or.inl rfl)) n
  have hq' : q ∈ Submonoid.closure (subsampledGenSet S s R) := Submonoid.closure_mono
    (fun _ hy ↦ Or.inr hy)
    (by rwa [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hq)
  exact mul_mem hpow hq'

/-- Disjointness of `excludedPowers s R` and `cosetProducts S s R` implies `R ∣ orderOf s`. -/
theorem dvd_orderOf_of_excludedPowers_disjoint {G : Type*} [Group G] [Finite G]
    {S : Set G} {s : G} {R : ℕ} (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts S s R) :
    R ∣ orderOf s := by
  by_contra hdvd
  exact hdisj 1 ⟨orderOf s, orderOf_pos s, hdvd, (pow_orderOf_eq_one s).symm⟩
    (one_mem_cosetProducts S s R)

/-- Disjointness of `excludedPowers s R` and `cosetProducts S s R` implies non-redundancy for
all `k > 0` with `¬ (R ∣ k)`. -/
theorem isNonRedundantPower_of_excludedPowers_disjoint {G : Type*} [Group G]
    {S : Set G} {s : G} {R : ℕ} (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts S s R)
    {k : ℕ} (hk : 0 < k) (hdvd : ¬ (R ∣ k)) : IsNonRedundantPower S s k := by
  intro _ hmem; apply hdisj (s ^ k) ⟨k, hk, hdvd, rfl⟩
  rw [cosetProducts_def, SetLike.mem_coe]; refine Submonoid.closure_mono ?_ hmem
  intro y hy
  exact show y ∈ {x : G | ∃ n : ℕ, ∃ q ∈ Subgroup.closure (S \ {s}), x = s ^ (n * R) * q} from
    ⟨0, y, Subgroup.subset_closure hy, by simp⟩

/-- Under `hdisj`, no excluded power belongs to `uniformSubsampleSet G S s R`. -/
theorem excludedPowers_disjoint_uniformSubsampleSet {G : Type*} [Group G]
    {S : Set G} {s : G} {R : ℕ} (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts S s R) :
    ∀ x ∈ excludedPowers s R, x ∉ uniformSubsampleSet G S s R :=
  fun x hx hmem ↦ hdisj x hx (uniformSubsampleSet_subset_cosetProducts S s R hmem)

/-- When `1 < R` and `excludedPowers s R` is disjoint from `cosetProducts S s R`,
`uniformSubsampleSubgroup G S s R < ⊤`. -/
theorem uniformSubsampleSubgroup_lt_top {G : Type*} [Group G] [Finite G]
    {S : Set G} {s : G} {R : ℕ} (hR : 1 < R)
    (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts S s R) :
    uniformSubsampleSubgroup G S s R < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  exact excludedPowers_disjoint_uniformSubsampleSet hdisj s
    ⟨1, Nat.one_pos, Nat.not_dvd_of_pos_of_lt Nat.one_pos hR, (pow_one s).symm⟩
    (by rw [← mem_uniformSubsampleSubgroup_iff, htop]; exact Subgroup.mem_top s)

/-- Closure-bounded properness: `< Subgroup.closure S` when `s ∈ S`, `1 < R`, and `hdisj`. -/
theorem uniformSubsampleSubgroup_lt_closure {G : Type*} [Group G] [Finite G]
    {S : Set G} {s : G} (hs : s ∈ S) {R : ℕ} (hR : 1 < R)
    (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts S s R) :
    uniformSubsampleSubgroup G S s R < Subgroup.closure S := by
  refine lt_of_le_of_ne (uniformSubsampleSubgroup_le_closure hs R) fun heq ↦ ?_
  exact excludedPowers_disjoint_uniformSubsampleSet hdisj s
    ⟨1, Nat.one_pos, Nat.not_dvd_of_pos_of_lt Nat.one_pos hR, (pow_one s).symm⟩
    (by rw [← mem_uniformSubsampleSubgroup_iff, heq]; exact Subgroup.subset_closure hs)

end SubgroupProperness

/-! ### 5. Compliance checking -/

section ComplianceCheck

/-- Computable element order in a finite group with decidable equality. -/
def elemOrder (G : Type*) [Group G] [Fintype G] [DecidableEq G] (s : G) : ℕ :=
  (((List.range (Fintype.card G)).map (· + 1)).find? (fun k ↦ decide (s ^ k = 1))).getD 0

theorem elemOrder_def (G : Type*) [Group G] [Fintype G] [DecidableEq G] (s : G) : elemOrder G s =
    (((List.range (Fintype.card G)).map (· + 1)).find? (fun k ↦ decide (s ^ k = 1))).getD 0 :=
  by rfl

@[simp] theorem elemOrder_eq_orderOf (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (s : G) : elemOrder G s = orderOf s := by
  rw [elemOrder_def]
  set l := (List.range (Fintype.card G)).map (· + 1)
  have hpos := orderOf_pos s
  have hle : orderOf s ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  cases hfind : l.find? (fun k ↦ decide (s ^ k = 1)) with
  | none =>
    have hmem : orderOf s ∈ l :=
      List.mem_map.mpr ⟨orderOf s - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel hpos⟩
    have := List.find?_eq_none.mp hfind (orderOf s) hmem
    simp [pow_orderOf_eq_one] at this
  | some k =>
    rw [Option.getD_some]
    obtain ⟨hpk, i, hi, hik, hlt⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hi_lt : i < Fintype.card G := by simpa [l] using hi
    have hki : k = i + 1 := hik.symm.trans (by simp [l])
    have hord_le : orderOf s ≤ k := orderOf_le_of_pow_eq_one (by omega) (of_decide_eq_true hpk)
    by_contra hne
    have hj := hlt (orderOf s - 1) (by omega)
    have hval : l[orderOf s - 1] = orderOf s := by simp [l, Nat.sub_add_cancel hpos]
    rw [hval] at hj; simp [pow_orderOf_eq_one] at hj

/-- Computable compliance check: verifies `R ∣ orderOf s` and ensures no `s ^ k` with
`¬ (R ∣ k)` lies in `cayleyBfsReachable G S s R`. -/
def checkCompliance (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : Bool :=
  let ord := elemOrder G s
  decide (R ∣ ord) &&
    let reach := cayleyBfsReachable G S s R
    !(List.range ord).any fun k ↦ decide (¬ (R ∣ k) ∧ s ^ k ∈ reach)

theorem checkCompliance_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : checkCompliance G S s R =
      (let ord := elemOrder G s; decide (R ∣ ord) &&
        let reach := cayleyBfsReachable G S s R
        !(List.range ord).any fun k ↦ decide (¬ (R ∣ k) ∧ s ^ k ∈ reach)) := by rfl

/-- Characterization of `checkCompliance G S s R = true`. -/
theorem checkCompliance_eq_true_iff (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (s : G) (R : ℕ) : checkCompliance G S s R = true ↔
      R ∣ orderOf s ∧
        ∀ k : ℕ, 0 < k → ¬ (R ∣ k) → s ^ k ∉ uniformSubsampleSet G (S : Set G) s R := by
  rw [checkCompliance_def, elemOrder_eq_orderOf]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, not_and, mem_cayleyBfsReachable_iff]
  constructor
  · rintro ⟨hdvd, hno⟩; refine ⟨hdvd, fun k _ hkdvd hmem ↦ ?_⟩
    have hk'dvd : ¬ (R ∣ k % orderOf s) := fun h ↦ hkdvd <| Nat.dvd_iff_mod_eq_zero.mpr <|
      (Nat.mod_mod_of_dvd k hdvd).symm.trans (Nat.dvd_iff_mod_eq_zero.mp h)
    exact (hno (k % orderOf s) (Nat.mod_lt k (orderOf_pos s)) hk'dvd)
      (pow_mod_orderOf s k ▸ hmem)
  · rintro ⟨hdvd, hno⟩; refine ⟨hdvd, fun k _ hkdvd ↦ hno k ?_ hkdvd⟩
    by_contra h0; have : k = 0 := by omega
    subst this; exact hkdvd (dvd_zero R)

/-- Soundness of `checkCompliance`: `1 < R` and compliance imply a proper subgroup. -/
theorem uniformSubsampleSubgroup_lt_top_of_checkCompliance
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {s : G} {R : ℕ} (hR : 1 < R) (hcomp : checkCompliance G S s R = true) :
    uniformSubsampleSubgroup G (S : Set G) s R < ⊤ := by
  rw [checkCompliance_eq_true_iff] at hcomp; rw [lt_top_iff_ne_top]; intro htop
  exact hcomp.2 1 Nat.one_pos (Nat.not_dvd_of_pos_of_lt Nat.one_pos hR)
    (by rw [pow_one, ← mem_uniformSubsampleSubgroup_iff, htop]; exact Subgroup.mem_top s)

/-- Completeness of `checkCompliance` relative to the disjointness hypothesis. -/
theorem checkCompliance_of_claim_hypotheses
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : Finset G} {s : G} {R : ℕ}
    (hdisj : ∀ x ∈ excludedPowers s R, x ∉ cosetProducts (S : Set G) s R) :
    checkCompliance G S s R = true := by
  rw [checkCompliance_eq_true_iff]
  exact ⟨dvd_orderOf_of_excludedPowers_disjoint hdisj,
    fun k hk hkdvd ↦ excludedPowers_disjoint_uniformSubsampleSet hdisj (s ^ k) ⟨k, hk, hkdvd, rfl⟩⟩

end ComplianceCheck

/-! ### 6. Generalized subsampling over prime factors -/

section GeneralizedSubsampling

/-- Prime factorization of `r` sorted in descending order. -/
def factorizeDesc (r : ℕ) : List ℕ := r.primeFactorsList.reverse

theorem factorizeDesc_def (r : ℕ) : factorizeDesc r = r.primeFactorsList.reverse := by rfl

/-- Every element of `factorizeDesc r` is prime. -/
theorem prime_of_mem_factorizeDesc {r p : ℕ} (hp : p ∈ factorizeDesc r) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp (factorizeDesc_def r ▸ hp))

/-- Every element of `factorizeDesc r` exceeds `1`. -/
theorem one_lt_of_mem_factorizeDesc {r p : ℕ} (hp : p ∈ factorizeDesc r) : 1 < p :=
  (prime_of_mem_factorizeDesc hp).one_lt

/-- `(factorizeDesc r).prod = r` for `r ≠ 0`. -/
theorem prod_factorizeDesc {r : ℕ} (hr : r ≠ 0) : (factorizeDesc r).prod = r := by
  rw [factorizeDesc_def, List.prod_reverse, Nat.prod_primeFactorsList hr]

/-- `factorizeDesc r ≠ [] ↔ 1 < r`. -/
theorem factorizeDesc_ne_nil_iff (r : ℕ) : factorizeDesc r ≠ [] ↔ 1 < r := by
  rw [factorizeDesc_def, ne_eq, List.reverse_eq_nil_iff, ← ne_eq, Nat.primeFactorsList_ne_nil]

/-- `factorizeDesc r` is sorted in descending (`≥`) order. -/
theorem sortedGE_factorizeDesc (r : ℕ) : (factorizeDesc r).SortedGE := by
  rw [factorizeDesc_def, List.sortedGE_reverse]; exact Nat.primeFactorsList_sorted r

/-- Selects the best compliant generator in `S` for prime factor `p` under comparator `better`. -/
def selectCompliant (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (S : List G) (p : ℕ) : Option G :=
  let Sfin := S.toFinset
  S.foldl (fun best s ↦
    if checkCompliance G Sfin s p then
      match best with | none => some s | some b => if better b s then some s else some b
    else best) none

theorem selectCompliant_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (S : List G) (p : ℕ) : selectCompliant G better S p =
      let Sfin := S.toFinset
      S.foldl (fun best s ↦
        if checkCompliance G Sfin s p then
          match best with | none => some s | some b => if better b s then some s else some b
        else best) none := by rfl

private lemma foldl_select_spec {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (Sfin : Finset G) (p : ℕ)
    (r : G → G → Prop) (hr_refl : ∀ a, r a a) (hr_trans : ∀ a b c, r a b → r b c → r a c)
    (hbetter : ∀ a b, (better a b = true → r a b) ∧ (better a b = false → r b a)) (L : List G) :
    (∀ s, L.foldl (fun best t ↦
      if checkCompliance G Sfin t p then
        match best with | none => some t | some b => if better b t then some t else some b
      else best) none = some s →
        s ∈ L ∧ checkCompliance G Sfin s p = true ∧
          ∀ t ∈ L, checkCompliance G Sfin t p = true → r t s) ∧
      (L.foldl (fun best t ↦
        if checkCompliance G Sfin t p then
          match best with | none => some t | some b => if better b t then some t else some b
        else best) none = none → ∀ t ∈ L, checkCompliance G Sfin t p ≠ true) := by
  let step : Option G → G → Option G := fun best t ↦
    if checkCompliance G Sfin t p then
      match best with | none => some t | some b => if better b t then some t else some b
    else best
  suffices h : (∀ s, L.foldl step none = some s →
      s ∈ L ∧ checkCompliance G Sfin s p = true ∧
        ∀ t ∈ L, checkCompliance G Sfin t p = true → r t s) ∧
      (L.foldl step none = none → ∀ t ∈ L, checkCompliance G Sfin t p ≠ true) from h
  induction L using List.reverseRecOn with
  | nil => exact ⟨(fun _ hs ↦ (by cases hs)), (fun _ _ ht ↦ (by cases ht))⟩
  | append_singleton L a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases ha : checkCompliance G Sfin a p = true
    · cases hacc : L.foldl step none with
      | none =>
        rw [show step none a = some a by simp [step, ha]]
        refine ⟨fun s hs ↦ ?_, fun h ↦ (by cases h)⟩; cases hs
        exact ⟨by simp, ha, fun t ht htc ↦ (List.mem_append.mp ht).elim
          (fun htL ↦ ((ih.2 hacc t htL) htc).elim)
          (fun hta ↦ by rw [List.mem_singleton.mp hta]; exact hr_refl a)⟩
      | some b =>
        obtain ⟨hb_mem, hb_comp, hb_max⟩ := ih.1 b hacc
        have hstep : ∃ m, step (some b) a = some m ∧ m ∈ L ++ [a] ∧
            checkCompliance G Sfin m p = true ∧ r b m ∧ r a m := by
          by_cases hba : better b a = true
          · exact ⟨a, by simp [step, ha, hba], by simp, ha, (hbetter b a).1 hba, hr_refl a⟩
          · have hbf := Bool.eq_false_iff.mpr hba
            exact ⟨b, by simp [step, ha, hbf], List.mem_append_left _ hb_mem, hb_comp, hr_refl b,
              (hbetter b a).2 hbf⟩
        rcases hstep with ⟨m, hm_eq, hm_mem, hm_comp, hbm, ham⟩; rw [hm_eq]
        refine ⟨fun s hs ↦ ?_, fun h ↦ (by cases h)⟩; cases hs
        exact ⟨hm_mem, hm_comp, fun t ht htc ↦ (List.mem_append.mp ht).elim
          (fun htL ↦ hr_trans t b m (hb_max t htL htc) hbm)
          (fun hta ↦ by rw [List.mem_singleton.mp hta]; exact ham)⟩
    · rw [show step (L.foldl step none) a = L.foldl step none by simp [step, ha]]
      refine ⟨fun s hs ↦ ?_, fun hnone t ht htc ↦ ?_⟩
      · obtain ⟨hs_mem, hs_comp, hs_max⟩ := ih.1 s hs
        exact ⟨List.mem_append_left _ hs_mem, hs_comp, fun t ht htc ↦
          (List.mem_append.mp ht).elim (fun htL ↦ hs_max t htL htc)
            (fun hta ↦ (ha (List.mem_singleton.mp hta ▸ htc)).elim)⟩
      · exact (List.mem_append.mp ht).elim (fun htL ↦ ih.2 hnone t htL htc)
          (fun hta ↦ ha (List.mem_singleton.mp hta ▸ htc))

/-- Specification for `selectCompliant`: any returned element lies in `S` and is compliant. -/
theorem selectCompliant_some_spec {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) {S : List G} {p : ℕ} {s : G}
    (hs : selectCompliant G better S p = some s) :
    s ∈ S ∧ checkCompliance G S.toFinset s p = true := by
  rw [selectCompliant_def] at hs
  have h := (foldl_select_spec better S.toFinset p (fun _ _ ↦ True) (fun _ ↦ trivial)
    (fun _ _ _ _ _ ↦ trivial) (fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩) S).1 s hs
  exact ⟨h.1, h.2.1⟩

/-- Single prime-factor step of generalized subgroup subsampling. -/
def generalSubsampleStep (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (acc : Option (List G × Finset G)) (p : ℕ) :
    Option (List G × Finset G) :=
  acc.bind fun (Scur, _) ↦
    (selectCompliant G better Scur p).map fun s ↦
      (Scur.map fun x ↦ if x = s then s ^ p else x, cayleyBfsReachable G Scur.toFinset s p)

theorem generalSubsampleStep_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (acc : Option (List G × Finset G)) (p : ℕ) :
    generalSubsampleStep G better acc p =
      acc.bind fun (Scur, _) ↦
        (selectCompliant G better Scur p).map fun s ↦
          (Scur.map fun x ↦ if x = s then s ^ p else x, cayleyBfsReachable G Scur.toFinset s p) :=
  by rfl

/-- Generalized subgroup subsampling parameterized by comparator `better`. -/
def generalSubsampleWith (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (S : List G) (R : ℕ) : Option (Finset G) :=
  ((factorizeDesc R).foldl (generalSubsampleStep G better) (some (S, Finset.univ))).map Prod.snd

theorem generalSubsampleWith_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (S : List G) (R : ℕ) :
    generalSubsampleWith G better S R =
      ((factorizeDesc R).foldl (generalSubsampleStep G better) (some (S, Finset.univ))).map
        Prod.snd := by rfl

/-- Generalized subgroup subsampling selecting a compliant generator of maximum order at each
prime factor. -/
def generalSubsampleMax (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : List G) (R : ℕ) : Option (Finset G) :=
  generalSubsampleWith G (fun b s ↦ decide (elemOrder G b < elemOrder G s)) S R

theorem generalSubsampleMax_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : List G) (R : ℕ) : generalSubsampleMax G S R =
      generalSubsampleWith G (fun b s ↦ decide (elemOrder G b < elemOrder G s)) S R := by rfl

/-- Generalized subgroup subsampling selecting a compliant generator of minimum order at each
prime factor. -/
def generalSubsampleMin (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : List G) (R : ℕ) : Option (Finset G) :=
  generalSubsampleWith G (fun b s ↦ decide (elemOrder G s < elemOrder G b)) S R

theorem generalSubsampleMin_def (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : List G) (R : ℕ) : generalSubsampleMin G S R =
      generalSubsampleWith G (fun b s ↦ decide (elemOrder G s < elemOrder G b)) S R := by rfl

/-- Max-order optimality of `selectCompliant` in `generalSubsampleMax`. -/
theorem selectMax_spec (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : List G} {p : ℕ} {s : G}
    (hs : selectCompliant G (fun b x ↦ decide (elemOrder G b < elemOrder G x)) S p = some s) :
    s ∈ S ∧ checkCompliance G S.toFinset s p = true ∧
      ∀ t ∈ S, checkCompliance G S.toFinset t p = true → orderOf t ≤ orderOf s := by
  rw [selectCompliant_def] at hs
  exact (foldl_select_spec (fun b x ↦ decide (elemOrder G b < elemOrder G x)) S.toFinset p
    (fun a b ↦ orderOf a ≤ orderOf b) (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans)
    (fun a b ↦ ⟨fun hab ↦ Nat.le_of_lt (by simpa using hab), fun hab ↦ by simpa using hab⟩)
    S).1 s hs

/-- Min-order optimality of `selectCompliant` in `generalSubsampleMin`. -/
theorem selectMin_spec (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : List G} {p : ℕ} {s : G}
    (hs : selectCompliant G (fun b x ↦ decide (elemOrder G x < elemOrder G b)) S p = some s) :
    s ∈ S ∧ checkCompliance G S.toFinset s p = true ∧
      ∀ t ∈ S, checkCompliance G S.toFinset t p = true → orderOf s ≤ orderOf t := by
  rw [selectCompliant_def] at hs
  exact (foldl_select_spec (fun b x ↦ decide (elemOrder G x < elemOrder G b)) S.toFinset p
    (fun a b ↦ orderOf b ≤ orderOf a) (fun _ ↦ le_rfl) (fun _ _ _ hab hbc ↦ le_trans hbc hab)
    (fun a b ↦ ⟨fun hab ↦ Nat.le_of_lt (by simpa using hab), fun hab ↦ by simpa using hab⟩)
    S).1 s hs

private lemma foldl_generalSubsampleStep_none (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (ps : List ℕ) :
    ps.foldl (generalSubsampleStep G better) none = none := by
  induction ps with | nil => rfl | cons _ _ ih => simp [generalSubsampleStep_def, ih]

private lemma toFinset_map_replace {G : Type*} [DecidableEq G]
    (l : List G) {s : G} (hs : s ∈ l) (a : G) :
    (l.map fun x ↦ if x = s then a else x).toFinset = insert a (l.toFinset.erase s) := by
  ext y; simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun ⟨x, hx, hfx⟩ ↦ ?_, fun h ↦ ?_⟩
  · split_ifs at hfx with h
    · exact .inl hfx.symm
    · exact .inr ⟨hfx ▸ h, hfx ▸ hx⟩
  · rcases h with rfl | ⟨hne, hy⟩
    · exact ⟨s, hs, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim⟩
    · exact ⟨y, hy, ite_eq_right_iff.mpr fun h ↦ (hne h).elim⟩

private lemma foldl_generalSubsampleStep_sound (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) (K : Subgroup G) :
    ∀ (ps : List ℕ) (Scur : List G) (Gcur : Finset G) (Sfinal : List G) (Hset : Finset G),
      ps ≠ [] → (∀ p ∈ ps, 1 < p) → Subgroup.closure (Scur.toFinset : Set G) ≤ K →
      ps.foldl (generalSubsampleStep G better) (some (Scur, Gcur)) = some (Sfinal, Hset) →
      ∃ H : Subgroup G, (H : Set G) = (Hset : Set G) ∧ H ≤ K ∧ H < ⊤ := by
  intro ps; induction ps with
  | nil => intro _ _ _ _ hne; exact (hne rfl).elim
  | cons p rest ih =>
    intro Scur Gcur Sfinal Hset _ hps hK hres
    simp only [List.foldl_cons] at hres
    have hp : 1 < p := hps p List.mem_cons_self
    cases hsel : selectCompliant G better Scur p with
    | none =>
      rw [show generalSubsampleStep G better (some (Scur, Gcur)) p = none by
        simp [generalSubsampleStep_def, hsel], foldl_generalSubsampleStep_none] at hres
      cases hres
    | some s =>
      obtain ⟨hs_mem, hs_comp⟩ := selectCompliant_some_spec better hsel
      set Snext : List G := Scur.map fun x ↦ if x = s then s ^ p else x
      set Gnext : Finset G := cayleyBfsReachable G Scur.toFinset s p
      rw [show generalSubsampleStep G better (some (Scur, Gcur)) p = some (Snext, Gnext) by
        simp [generalSubsampleStep_def, hsel, Snext, Gnext]] at hres
      let H := uniformSubsampleSubgroup G (Scur.toFinset : Set G) s p
      have hH_le : H ≤ K :=
        le_trans (uniformSubsampleSubgroup_le_closure (List.mem_toFinset.mpr hs_mem) p) hK
      cases rest with
      | nil =>
        simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨_, rfl⟩
        exact ⟨H, by rw [coe_uniformSubsampleSubgroup, coe_cayleyBfsReachable], hH_le,
          uniformSubsampleSubgroup_lt_top_of_checkCompliance G hp hs_comp⟩
      | cons _ _ =>
        have hSnext_coe :
            (Snext.toFinset : Set G) = subsampledGenSet (Scur.toFinset : Set G) s p := by
          rw [toFinset_map_replace Scur hs_mem (s ^ p)]
          exact coe_subsampledGenFinset Scur.toFinset s p
        have hSnext_le : Subgroup.closure (Snext.toFinset : Set G) ≤ K := by
          rw [hSnext_coe, ← uniformSubsampleSubgroup_eq_closure]; exact hH_le
        exact ih Snext Gnext Sfinal Hset (by simp)
          (fun x hx ↦ hps x (List.mem_cons_of_mem p hx)) hSnext_le hres

/-- Closure-bounded soundness of `generalSubsampleWith`. -/
theorem generalSubsampleWith_some_le_closure (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (better : G → G → Bool) {S : List G} {R : ℕ} {Hset : Finset G}
    (hR : 1 < R) (hres : generalSubsampleWith G better S R = some Hset) :
    ∃ H : Subgroup G, (H : Set G) = (Hset : Set G) ∧
      H ≤ Subgroup.closure (S.toFinset : Set G) ∧ H < ⊤ := by
  rw [generalSubsampleWith_def, Option.map_eq_some_iff] at hres
  rcases hres with ⟨⟨Sfinal, Hset'⟩, hfold, rfl⟩
  exact foldl_generalSubsampleStep_sound G better (Subgroup.closure (S.toFinset : Set G))
    (factorizeDesc R) S Finset.univ Sfinal Hset'
    ((factorizeDesc_ne_nil_iff R).mpr hR) (fun p hp ↦ one_lt_of_mem_factorizeDesc hp)
    le_rfl hfold

/-- Soundness of `generalSubsampleMax`: `1 < R` and `generalSubsampleMax G S R = some Hset`
imply `Hset` is the carrier of a proper subgroup `H < ⊤`. -/
theorem generalSubsampleMax_some_subgroup_lt (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : List G} {R : ℕ} {Hset : Finset G}
    (hR : 1 < R) (hres : generalSubsampleMax G S R = some Hset) :
    ∃ H : Subgroup G, (H : Set G) = (Hset : Set G) ∧ H < ⊤ := by
  obtain ⟨H, hcoe, _, hlt⟩ := generalSubsampleWith_some_le_closure G _ hR hres; exact ⟨H, hcoe, hlt⟩

/-- Closure-bounded soundness of `generalSubsampleMax`. -/
theorem generalSubsampleMax_some_le_closure (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : List G} {R : ℕ} {Hset : Finset G}
    (hR : 1 < R) (hres : generalSubsampleMax G S R = some Hset) :
    ∃ H : Subgroup G, (H : Set G) = (Hset : Set G) ∧
      H ≤ Subgroup.closure (S.toFinset : Set G) ∧ H < ⊤ :=
  generalSubsampleWith_some_le_closure G _ hR hres

/-- Soundness of `generalSubsampleMin`: `1 < R` and `generalSubsampleMin G S R = some Hset`
imply `Hset` is the carrier of a proper subgroup `H < ⊤`. -/
theorem generalSubsampleMin_some_subgroup_lt (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {S : List G} {R : ℕ} {Hset : Finset G}
    (hR : 1 < R) (hres : generalSubsampleMin G S R = some Hset) :
    ∃ H : Subgroup G, (H : Set G) = (Hset : Set G) ∧ H < ⊤ := by
  obtain ⟨H, hcoe, _, hlt⟩ := generalSubsampleWith_some_le_closure G _ hR hres; exact ⟨H, hcoe, hlt⟩

end GeneralizedSubsampling

/-! ### 7. Concrete non-vacuity witnesses -/

section Witnesses

private lemma zmod_four_pow_val (k : ℕ) :
    (Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 4)) ^ k)).val % 2 = k % 2 := by
  have h : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 4)) ^ k) = (k : ZMod 4) := by
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
  rw [h, ZMod.val_natCast]; omega

/-- Non-vacuity and separation check on `Multiplicative (ZMod 4)` (`R = 2`, compliant) and
`Multiplicative (ZMod 3)` (`R = 2`, non-compliant). -/
theorem exists_cyclic_subsampling_witnesses :
    (let G := Multiplicative (ZMod 4)
     let g : G := Multiplicative.ofAdd (1 : ZMod 4)
     let S : Finset G := {g}
     IsGeneratingSet (S : Set G) ∧ IsMinimalGeneratingSet (S : Set G) ∧
       checkCompliance G S g 2 = true ∧ uniformSubsampleSubgroup G (S : Set G) g 2 < ⊤ ∧
       ∃ Hset : Finset G, generalSubsampleMax G [g] 2 = some Hset) ∧
      (let H := Multiplicative (ZMod 3)
       let h : H := Multiplicative.ofAdd (1 : ZMod 3)
       checkCompliance H {h} h 2 = false) := by
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  have hpow4 : ∀ n : ℕ, g ^ n = Multiplicative.ofAdd (n : ZMod 4) := fun n ↦ by
    apply Multiplicative.toAdd.injective; rw [toAdd_pow]; simp [g]
  have hgen : IsGeneratingSet ({g} : Set (Multiplicative (ZMod 4))) := by
    rw [isGeneratingSet_iff, Subgroup.eq_top_iff']; intro x
    exact (show g ^ (Multiplicative.toAdd x).val = x by
      rw [hpow4, ZMod.natCast_zmod_val, ofAdd_toAdd]) ▸ pow_mem (Subgroup.subset_closure rfl) _
  have hdisj : ∀ x ∈ excludedPowers g 2,
      x ∉ cosetProducts ({g} : Set (Multiplicative (ZMod 4))) g 2 := by
    have heven : ∀ x ∈ cosetProducts ({g} : Set (Multiplicative (ZMod 4))) g 2,
        (Multiplicative.toAdd x).val % 2 = 0 := by
      intro x hx; rw [cosetProducts_def, SetLike.mem_coe] at hx
      induction hx using Submonoid.closure_induction with
      | mem _ hy =>
        rcases hy with ⟨n, q, hq, rfl⟩
        have hq1 : q = 1 := by simpa [Set.sdiff_self] using hq
        rw [hq1, mul_one, zmod_four_pow_val]; omega
      | one => simp
      | mul _ _ _ _ ha hb => rw [toAdd_mul, ZMod.val_add]; omega
    rintro x ⟨k, _, hkdvd, rfl⟩ hx
    exact hkdvd (Nat.dvd_of_mod_eq_zero ((zmod_four_pow_val k).symm.trans (heven (g ^ k) hx)))
  have hcomp : checkCompliance (Multiplicative (ZMod 4)) {g} g 2 = true :=
    checkCompliance_of_claim_hypotheses (Multiplicative (ZMod 4)) (by simpa using hdisj)
  refine ⟨⟨by simpa using hgen, ?_, hcomp, ?_, ?_⟩, ?_⟩
  · rw [isMinimalGeneratingSet_iff]; refine ⟨by simpa using hgen, fun s hs htop ↦ ?_⟩
    have hs' : s = g := by simpa using hs
    subst hs'; rw [Finset.coe_singleton, Set.sdiff_self, Subgroup.closure_empty] at htop
    have h1 : g ∈ (⊥ : Subgroup (Multiplicative (ZMod 4))) := htop ▸ Subgroup.mem_top g
    exact absurd (by simpa [g] using congrArg (fun x ↦ Multiplicative.toAdd x) h1)
      (by decide : (1 : ZMod 4) ≠ 0)
  · simpa using uniformSubsampleSubgroup_lt_top_of_checkCompliance (Multiplicative (ZMod 4))
      Nat.one_lt_two hcomp
  · refine ⟨cayleyBfsReachable (Multiplicative (ZMod 4)) {g} g 2, ?_⟩
    have hf2 : factorizeDesc 2 = [2] := by rw [factorizeDesc_def, Nat.primeFactorsList_two]; rfl
    have hsel : selectCompliant (Multiplicative (ZMod 4))
        (fun b s ↦ decide (elemOrder (Multiplicative (ZMod 4)) b <
          elemOrder (Multiplicative (ZMod 4)) s)) [g] 2 = some g := by
      rw [selectCompliant_def]; simp only [List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, List.foldl_cons, List.foldl_nil, hcomp, ite_true]
    rw [generalSubsampleMax_def, generalSubsampleWith_def, hf2, List.foldl_cons, List.foldl_nil,
      generalSubsampleStep_def, Option.bind_some]
    dsimp only; rw [hsel]
    simp only [Option.map_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [show (Multiplicative.ofAdd (1 : ZMod 4)) = g from rfl]
  · let h : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    rw [Bool.eq_false_iff]; intro htrue; rw [checkCompliance_eq_true_iff] at htrue
    have h3 : h ^ 3 = 1 := by apply Multiplicative.toAdd.injective; decide
    have hne1 : orderOf h ≠ 1 := fun h1 ↦ absurd
      (congrArg (fun x : Multiplicative (ZMod 3) ↦ Multiplicative.toAdd x)
        (orderOf_eq_one_iff.mp h1)) (by decide : (1 : ZMod 3) ≠ 0)
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3) with h1 | h3'
    · exact hne1 h1
    · exact absurd (h3' ▸ htrue.1) (by decide)

end Witnesses

end Papers.arxiv_2504_17258
