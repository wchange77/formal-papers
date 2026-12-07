module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2601_12361.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Trace Cardinality Bounds and Trace Extraction for Finite Kripke Structures

This module formalizes Observation `proofs:treeremark` (Section 3) and Observation
`proofs:dagremark` (Section 4) of Finkbeiner, Frenkel, and Rohde (`arXiv:2601.12361`), together
with polynomial-time trace extraction for tree-shaped Kripke structures and complete path
enumeration for acyclic Kripke structures.

## Main definitions

* `treeParent`, `treeStatePath`, `treeTraceOfState`, `extractTreeTraces`: polynomial-time trace
  extraction for tree-shaped Kripke structures.
* `extractAcyclicPaths`, `extractAcyclicTraces`, `treeOfFinTraces`: finite trace enumeration and
  tree unrolling for acyclic Kripke structures.

## Main results

* `acyclic_exists_topoOrder`, `acyclic_card_traces_le` (Observation `proofs:dagremark`): an
  acyclic Kripke structure with `n` states has at most `2^n` traces.
* `tree_leaf_unique_path`, `tree_traces_eq_extract`, `tree_card_traces_le`
  (Observation `proofs:treeremark`): a tree-shaped Kripke structure with `n` states has at most
  `n` traces, with each leaf corresponding to a unique trace.
* `computableInPolyTime_extractTreeTraces`: polynomial-time trace extraction on trees.
* `acyclic_traces_eq_extract`, `extractAcyclicTraces_length_le`: exact trace extraction for
  acyclic Kripke structures with length bound `≤ 2^n`.
-/

public section

namespace Papers.arxiv_2601_12361

open Turing.MultiTapeTM

/-! ### Observation `proofs:dagremark`: Topological Ordering and Exponential Trace Bound -/

/-- Every acyclic Kripke structure admits a strict topological order `τ : ℕ → ℕ` on strict
edges (`∀ u v, K.StrictEdge u v → τ u < τ v`). -/
theorem acyclic_exists_topoOrder {K : KripkeStructure} (hK : K.IsAcyclic) :
    ∃ τ : ℕ → ℕ, ∀ u v, K.StrictEdge u v → τ u < τ v := by
  classical
  let anc (u : ℕ) : Finset ℕ :=
    (Finset.range K.numStates).filter fun x ↦ Relation.TransGen K.StrictEdge x u
  refine ⟨fun u ↦ (anc u).card, fun u v huv ↦ Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · simp only [anc, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, Relation.TransGen.tail hx.2 huv⟩
  · have hu_lt : u < K.numStates := (hK.1.2.1 _ huv.1).1
    have hu_in_v : u ∈ anc v := by
      simp only [anc, Finset.mem_filter, Finset.mem_range]
      exact ⟨hu_lt, Relation.TransGen.single huv⟩
    rw [← heq] at hu_in_v
    simp only [anc, Finset.mem_filter] at hu_in_v
    exact hK.2.1 u hu_in_v.2

/-- Every infinite path in an acyclic Kripke structure reaches a leaf in fewer than `K.numStates`
steps and stutters at that leaf forever after. -/
theorem acyclic_path_eventually_leaf {K : KripkeStructure} (hK : K.IsAcyclic)
    {p : ℕ → ℕ} (hp : K.IsPath p) :
    ∃ m < K.numStates,
      K.IsLeaf (p m) ∧
      (∀ i < m, K.StrictEdge (p i) (p (i + 1))) ∧
      (∀ i, m ≤ i → p i = p m) := by
  classical
  have hp_lt : ∀ i, p i < K.numStates := by
    intro i
    cases i with
    | zero => rw [hp.1]; exact hK.1.1
    | succ i => exact (hK.1.2.1 _ (hp.2 i)).2
  have hhit : ∃ i, p i = p (i + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ i, K.StrictEdge (p i) (p (i + 1)) := fun i ↦ ⟨hp.2 i, hno i⟩
    obtain ⟨τ, hτ⟩ := acyclic_exists_topoOrder hK
    have hmono : StrictMono (τ ∘ p) := strictMono_nat_of_lt_succ fun i ↦ hτ _ _ (hstrict i)
    have hinj : Function.Injective p := fun a b hab ↦ hmono.injective (congrArg τ hab)
    have hfin : (Set.range p).Finite :=
      (Finset.finite_toSet (Finset.range K.numStates)).subset
        (by rintro _ ⟨i, rfl⟩; exact Finset.mem_range.mpr (hp_lt i))
    rw [← Set.image_univ] at hfin
    exact Set.infinite_univ (hfin.of_finite_image hinj.injOn)
  let m := Nat.find hhit
  have hm_eq : p m = p (m + 1) := Nat.find_spec hhit
  have hm_strict : ∀ i < m, K.StrictEdge (p i) (p (i + 1)) :=
    fun i hi ↦ ⟨hp.2 i, Nat.find_min hhit hi⟩
  have hconst : ∀ i, m ≤ i → p i = p m := by
    intro i hi
    have hself : (p m, p m) ∈ K.edges := by
      have := hp.2 m
      rwa [← hm_eq] at this
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      have hk := hp.2 k
      rw [ih] at hk
      exact hK.2.2 (p m) hself (p (k + 1)) hk
  have hm_lt : m < K.numStates := by
    obtain ⟨τ, hτ⟩ := acyclic_exists_topoOrder hK
    have hinj : ∀ a ≤ m, ∀ b ≤ m, p a = p b → a = b := by
      have hinc : ∀ a b, a < b → b ≤ m → τ (p a) < τ (p b) := by
        intro a b hab hbm
        induction b with
        | zero => omega
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
          · exact hτ _ _ (hm_strict a (by omega))
          · exact (ih hlt (by omega)).trans (hτ _ _ (hm_strict b (by omega)))
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hinc a b hlt hb) (congrArg τ hab)
      · exact ne_of_gt (hinc b a hgt ha) (congrArg τ hab)
    have hcard : (Finset.range (m + 1)).card ≤ (Finset.range K.numStates).card := by
      have hsub : (Finset.range (m + 1)).image p ⊆ Finset.range K.numStates := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (hp_lt i)
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        exact hinj a (by omega) b (by omega) hab)] at this
    simp only [Finset.card_range] at hcard
    omega
  refine ⟨m, hm_lt, ⟨hp_lt m, ?_⟩, hm_strict, hconst⟩
  have := hp.2 m
  rwa [← hm_eq] at this

/-- **Observation `proofs:dagremark` (`main.tex:520-523`)**: An acyclic Kripke structure with `n`
states has at most `2^n` traces. -/
theorem acyclic_card_traces_le {K : KripkeStructure} (hK : K.IsAcyclic) :
    K.traces.Finite ∧ K.traces.ncard ≤ 2 ^ K.numStates := by
  classical
  obtain ⟨τ, hτ⟩ := acyclic_exists_topoOrder hK
  -- Map each trace `t ∈ K.traces` to the finite vertex set of its canonical path's simple prefix.
  let prefixSet (p : ℕ → ℕ) (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).image p
  have huniq_path : ∀ p₁ p₂ m₁ m₂,
      K.IsPath p₁ → K.IsPath p₂ →
      (∀ i < m₁, K.StrictEdge (p₁ i) (p₁ (i + 1))) →
      (∀ i, m₁ ≤ i → p₁ i = p₁ m₁) →
      (∀ i < m₂, K.StrictEdge (p₂ i) (p₂ (i + 1))) →
      (∀ i, m₂ ≤ i → p₂ i = p₂ m₂) →
      prefixSet p₁ m₁ = prefixSet p₂ m₂ → p₁ = p₂ := by
    intro p₁ p₂ m₁ m₂ _ _ hs₁ hc₁ hs₂ hc₂ hset
    have hinc₁ : ∀ a b, a < b → b ≤ m₁ → τ (p₁ a) < τ (p₁ b) := by
      intro a b hab hbm
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hτ _ _ (hs₁ a (by omega))
        · exact (ih hlt (by omega)).trans (hτ _ _ (hs₁ b (by omega)))
    have hinc₂ : ∀ a b, a < b → b ≤ m₂ → τ (p₂ a) < τ (p₂ b) := by
      intro a b hab hbm
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hτ _ _ (hs₂ a (by omega))
        · exact (ih hlt (by omega)).trans (hτ _ _ (hs₂ b (by omega)))
    have hcard : m₁ + 1 = m₂ + 1 := by
      have hc1 : (prefixSet p₁ m₁).card = m₁ + 1 := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (hinc₁ a b hlt (by omega)) (congrArg τ hab)
          · exact ne_of_gt (hinc₁ b a hgt (by omega)) (congrArg τ hab)
      have hc2 : (prefixSet p₂ m₂).card = m₂ + 1 := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (hinc₂ a b hlt (by omega)) (congrArg τ hab)
          · exact ne_of_gt (hinc₂ b a hgt (by omega)) (congrArg τ hab)
      rw [← hc1, ← hc2, hset]
    have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    have heq_le : ∀ i ≤ m₁, p₁ i = p₂ i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        have h1mem : p₁ i ∈ prefixSet p₂ m₁ := by
          rw [← hset]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
        have h2mem : p₂ i ∈ prefixSet p₁ m₁ := by
          rw [hset]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
        rcases Finset.mem_image.mp h1mem with ⟨j₂, hj₂, hj₂_eq⟩
        rcases Finset.mem_image.mp h2mem with ⟨j₁, hj₁, hj₁_eq⟩
        simp only [Finset.mem_range] at hj₁ hj₂
        have hj₂_ge : i ≤ j₂ := by
          by_contra hlt
          have hlt' : j₂ < i := by omega
          have heq := ih j₂ hlt' (by omega)
          rw [← heq] at hj₂_eq
          exact ne_of_lt (hinc₁ j₂ i hlt' hi) (congrArg τ hj₂_eq)
        have hj₁_ge : i ≤ j₁ := by
          by_contra hlt
          have hlt' : j₁ < i := by omega
          have heq := ih j₁ hlt' (by omega)
          rw [heq] at hj₁_eq
          exact ne_of_lt (hinc₂ j₁ i hlt' hi) (congrArg τ hj₁_eq)
        rcases Nat.eq_or_lt_of_le hj₂_ge with rfl | hj₂_gt
        · exact hj₂_eq.symm
        · rcases Nat.eq_or_lt_of_le hj₁_ge with rfl | hj₁_gt
          · exact hj₁_eq
          · have hlt1 : τ (p₁ i) < τ (p₁ j₁) := hinc₁ i j₁ hj₁_gt (by omega)
            have hlt2 : τ (p₂ i) < τ (p₂ j₂) := hinc₂ i j₂ hj₂_gt (by omega)
            rw [hj₁_eq] at hlt1
            rw [hj₂_eq] at hlt2
            omega
    funext i
    by_cases hi : i ≤ m₁
    · exact heq_le i hi
    · rw [hc₁ i (by omega), hc₂ i (by omega)]
      exact heq_le m₁ le_rfl
  -- Map each trace `t ∈ K.traces` to its canonical path's finite prefix vertex set.
  let toSet (t : Trace) : Finset ℕ :=
    if ht : t ∈ K.traces then
      let p := ht.choose
      let hp := ht.choose_spec.1
      let hm := acyclic_path_eventually_leaf hK hp
      prefixSet p hm.choose
    else ∅
  have hmaps :
      Set.MapsTo toSet K.traces ((Finset.range K.numStates).powerset : Set (Finset ℕ)) := by
    intro t ht
    simp only [toSet, dite_eq_left ht, Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hp := ht.choose_spec.1
    cases i with
    | zero => rw [hp.1]; exact Finset.mem_range.mpr hK.1.1
    | succ i => exact Finset.mem_range.mpr (hK.1.2.1 _ (hp.2 i)).2
  have hinj : Set.InjOn toSet K.traces := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [toSet, dite_eq_left ht₁, dite_eq_left ht₂] at heq
    have hp₁ := ht₁.choose_spec
    have hp₂ := ht₂.choose_spec
    have hm₁ := (acyclic_path_eventually_leaf hK hp₁.1).choose_spec
    have hm₂ := (acyclic_path_eventually_leaf hK hp₂.1).choose_spec
    have hpeq := huniq_path _ _ _ _ hp₁.1 hp₂.1 hm₁.2.2.1 hm₁.2.2.2 hm₂.2.2.1 hm₂.2.2.2 heq
    rw [hp₁.2, hp₂.2, hpeq]
  have hfin_pow :
      (((Finset.range K.numStates).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)).Finite :=
    Finset.finite_toSet _
  have hfin : K.traces.Finite :=
    (hfin_pow.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
  refine ⟨hfin, ?_⟩
  have hle : K.traces.ncard ≤
      (((Finset.range K.numStates).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn toSet (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    · exact hmaps (hfin.mem_toFinset.mp ht)
    · exact hinj (hfin.mem_toFinset.mp ht₁) (hfin.mem_toFinset.mp ht₂) h
  rw [Set.ncard_coe_finset, Finset.card_powerset, Finset.card_range] at hle
  exact hle

/-! ### Observation `proofs:treeremark`: Tree Trace Extraction and Linear Trace Bound -/

/-- Return the unique strict parent of state `s` in a tree-shaped Kripke structure (or `K.init`
if `s = K.init` or none exists). -/
@[expose]
def treeParent (K : KripkeStructure) (s : ℕ) : ℕ :=
  ((K.edges.find? fun e ↦ decide (e.1 ≠ s) && decide (e.2 = s)).map Prod.fst).getD K.init

/-- One backward step prepending the strict parent of the current head state unless it is
already `K.init`. -/
@[expose]
def treePathStep (K : KripkeStructure) (path : List ℕ) : List ℕ :=
  let head := path.headD K.init
  if head = K.init then path else treeParent K head :: path

/-- The simple state-path from `K.init` down to `s` in a tree-shaped Kripke structure `K`. -/
@[expose]
def treeStatePath (K : KripkeStructure) (s : ℕ) : List ℕ :=
  (treePathStep K)^[K.numStates] [s]

/-- The finite stuttering trace along the unique root-to-`s` path in `K`. -/
@[expose]
def treeTraceOfState (K : KripkeStructure) (s : ℕ) : FinTrace :=
  (treeStatePath K s).map fun v ↦ K.labels.getD v []

/-- Extract the finite stuttering traces corresponding to all leaves of `K`. -/
@[expose]
def extractTreeTraces (K : KripkeStructure) : List FinTrace :=
  ((List.range K.numStates).filter fun s ↦ K.edges.contains (s, s)).map (treeTraceOfState K)

theorem treeParent_spec {K : KripkeStructure} (hK : K.IsTreeShaped)
    {s : ℕ} (hs : s < K.numStates) (hne : s ≠ K.init) :
    K.StrictEdge (treeParent K s) s := by
  obtain ⟨p, ⟨hpne, hpe⟩, huniq⟩ := hK.2.1 s hs hne
  unfold treeParent
  cases hfind : K.edges.find? (fun e ↦ decide (e.1 ≠ s) && decide (e.2 = s)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (p, s) hpe
    simp [hpne] at hnone
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hsat := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsat
    simp only [Option.map_some, Option.getD_some]
    exact ⟨by rwa [← hsat.2], hsat.1⟩

theorem treeParent_eq_of_strictEdge {K : KripkeStructure} (hK : K.IsTreeShaped)
    {u v : ℕ} (huv : K.StrictEdge u v) : treeParent K v = u := by
  have hv_lt : v < K.numStates := (hK.1.1.2.1 _ huv.1).2
  have hv_ne : v ≠ K.init := fun heq ↦ hK.2.2.1 u (heq ▸ huv.2) (heq ▸ huv.1)
  obtain ⟨_, _, huniq⟩ := hK.2.1 v hv_lt hv_ne
  have hp := treeParent_spec hK hv_lt hv_ne
  exact (huniq _ ⟨hp.2, hp.1⟩).trans (huniq _ ⟨huv.2, huv.1⟩).symm

private theorem treePathStep_prefix_eq {K : KripkeStructure} (hK : K.IsTreeShaped)
    {p : ℕ → ℕ} {m : ℕ} (hp0 : p 0 = K.init)
    (hs : ∀ i < m, K.StrictEdge (p i) (p (i + 1))) :
    ∀ k ≤ m,
      (treePathStep K)^[k] [p m] = (List.range (k + 1)).map fun j ↦ p (m - k + j) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hne : p (m - k) ≠ K.init := by
      have hidx : 0 < m - k := by omega
      have hreach : Relation.TransGen K.StrictEdge (p 0) (p (m - k)) := by
        have hstep : ∀ d, 1 ≤ d → d ≤ m → Relation.TransGen K.StrictEdge (p 0) (p d) := by
          intro d hd hdm
          induction d with
          | zero => omega
          | succ d ihd =>
            rcases Nat.eq_zero_or_pos d with rfl | hd'
            · exact Relation.TransGen.single (hs 0 (by omega))
            · exact Relation.TransGen.tail (ihd hd' (by omega)) (hs d (by omega))
        exact hstep (m - k) hidx (by omega)
      intro heq
      rw [hp0, heq] at hreach
      exact hK.1.2.1 K.init hreach
    have hpar : treeParent K (p (m - k)) = p (m - (k + 1)) := by
      have hstep := hs (m - (k + 1)) (by omega)
      have hadd : m - (k + 1) + 1 = m - k := by omega
      rw [hadd] at hstep
      exact treeParent_eq_of_strictEdge hK hstep
    have hhead : ((List.range (k + 1)).map fun j ↦ p (m - k + j)).headD K.init = p (m - k) := by
      simp [List.range_succ_eq_map]
    simp only [treePathStep, hhead, hne, ↓reduceIte, hpar]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        congr 1
        omega

private theorem treePathStep_fix {K : KripkeStructure} {l : List ℕ}
    (hhead : l.headD K.init = K.init) :
    ∀ k, (treePathStep K)^[k] l = l := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold treePathStep
    rw [hhead]
    simp

/-- On a tree-shaped Kripke structure, every infinite path `p` hitting leaf `p m` at step `m`
satisfies `treeStatePath K (p m) = [p 0, p 1, ..., p m]`, and `p` is uniquely determined by
its leaf `p m`. -/
theorem tree_leaf_unique_path {K : KripkeStructure} (hK : K.IsTreeShaped)
    {p : ℕ → ℕ} (hp : K.IsPath p) :
    ∃ m < K.numStates, K.IsLeaf (p m) ∧
      treeStatePath K (p m) = (List.range (m + 1)).map p ∧
      K.traceOfPath p = (treeTraceOfState K (p m)).toTrace := by
  obtain ⟨m, hm_lt, hleaf, hstrict, hconst⟩ := acyclic_path_eventually_leaf hK.isAcyclic hp
  refine ⟨m, hm_lt, hleaf, ?_, ?_⟩
  · unfold treeStatePath
    have hsplit : K.numStates = (K.numStates - m) + m := by omega
    rw [hsplit, Function.iterate_add_apply]
    have h1 := treePathStep_prefix_eq hK hp.1 hstrict m le_rfl
    simp only [Nat.sub_self, Nat.zero_add] at h1
    rw [h1]
    have hhead : ((List.range (m + 1)).map p).headD K.init = K.init := by
      simp [List.range_succ_eq_map, hp.1]
    exact treePathStep_fix hhead (K.numStates - m)
  · have hpath : treeStatePath K (p m) = (List.range (m + 1)).map p := by
      unfold treeStatePath
      have hsplit : K.numStates = (K.numStates - m) + m := by omega
      rw [hsplit, Function.iterate_add_apply]
      have h1 := treePathStep_prefix_eq hK hp.1 hstrict m le_rfl
      simp only [Nat.sub_self, Nat.zero_add] at h1
      rw [h1]
      have hhead : ((List.range (m + 1)).map p).headD K.init = K.init := by
        simp [List.range_succ_eq_map, hp.1]
      exact treePathStep_fix hhead (K.numStates - m)
    funext i
    ext a
    simp only [KripkeStructure.mem_traceOfPath_iff, treeTraceOfState, hpath,
      FinTrace.mem_toTrace_iff, List.length_map, List.length_range, Nat.add_sub_cancel]
    by_cases hi : i ≤ m
    · simp only [min_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < m + 1), Option.map_some, Option.getD_some]
    · simp only [min_eq_right (by omega : m ≤ i), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : m < m + 1), Option.map_some, Option.getD_some,
        hconst i (by omega)]

/-- Every leaf `s` of a tree-shaped Kripke structure induces a trace `treeTraceOfState K s` in
`K.traces`. -/
theorem treeTraceOfState_mem_traces {K : KripkeStructure} (hK : K.IsTreeShaped)
    {s : ℕ} (hleaf : K.IsLeaf s) :
    (treeTraceOfState K s).toTrace ∈ K.traces := by
  by_cases hs : s = K.init
  · subst hs
    have hp : K.IsPath (fun _ ↦ K.init) := ⟨rfl, fun _ ↦ hleaf.2⟩
    obtain ⟨m, _, _, _, htr⟩ := tree_leaf_unique_path hK hp
    exact ⟨fun _ ↦ K.init, hp, htr.symm⟩
  · have hreach := hK.reachable_from_init hleaf.1 hs
    obtain ⟨m, hm1, hcomp⟩ := (K.transGen_strictEdge_iff_exists_strictWalk).mp hreach
    obtain ⟨f, hf0, hfm, hfstep⟩ := hcomp.exists_fun
    let p : ℕ → ℕ := fun i ↦ if i ≤ m then f i else s
    have hp : K.IsPath p := by
      refine ⟨by simp [p, hf0], fun i ↦ ?_⟩
      by_cases hi : i < m
      · by_cases hi1 : i + 1 ≤ m
        · simp only [p, show i ≤ m by omega, hi1, ↓reduceIte]
          exact (hfstep i hi).1
        · omega
      · by_cases him : i = m
        · subst him
          simp only [p, le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, hfm]
          exact hleaf.2
        · simp only [p, show ¬ (i ≤ m) by omega, show ¬ (i + 1 ≤ m) by omega, ↓reduceIte]
          exact hleaf.2
    obtain ⟨m', _, hleaf', hpath', htr⟩ := tree_leaf_unique_path hK hp
    have hpm' : p m' = s := by
      by_cases hlt : m' < m
      · have he : K.StrictEdge (p m') (p (m' + 1)) := by
          simp only [p, show m' ≤ m by omega, show m' + 1 ≤ m by omega, ↓reduceIte]
          exact hfstep m' hlt
        exact (he.2 (hK.1.2.2 _ hleaf'.2 _ he.1).symm).elim
      · by_cases heq : m' = m
        · simp [p, heq, hfm]
        · simp [p, show ¬ (m' ≤ m) by omega]
    rw [hpm'] at htr
    exact ⟨p, hp, htr.symm⟩

/-- Exact characterization of `K.traces` via `extractTreeTraces K` on tree-shaped structures. -/
theorem tree_traces_eq_extract {K : KripkeStructure} (hK : K.IsTreeShaped) :
    K.traces = { t | ∃ w ∈ extractTreeTraces K, t = w.toTrace } := by
  ext t
  simp only [Set.mem_ofPred_eq, extractTreeTraces, List.mem_map, List.mem_filter, List.mem_range,
    List.contains_iff_mem]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨m, _, hleaf, _, htr⟩ := tree_leaf_unique_path hK hp
    exact ⟨treeTraceOfState K (p m), ⟨p m, ⟨hleaf.1, hleaf.2⟩, rfl⟩, htr⟩
  · rintro ⟨w, ⟨s, ⟨hs, hss⟩, rfl⟩, rfl⟩
    exact treeTraceOfState_mem_traces hK ⟨hs, hss⟩

theorem extractTreeTraces_length_le (K : KripkeStructure) :
    (extractTreeTraces K).length ≤ K.numStates := by
  unfold extractTreeTraces
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_treeStatePath_le (K : KripkeStructure) (s : ℕ) :
    (treeStatePath K s).length ≤ K.numStates + 1 := by
  have hstep : ∀ k, ((treePathStep K)^[k] [s]).length ≤ k + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [treePathStep]
      split_ifs
      · omega
      · simp only [List.length_cons]
        omega
  exact hstep K.numStates

theorem length_mem_extractTreeTraces_le {K : KripkeStructure} {w : FinTrace}
    (hw : w ∈ extractTreeTraces K) :
    w.length ≤ K.numStates + 1 := by
  unfold extractTreeTraces at hw
  rcases List.mem_map.mp hw with ⟨s, _, rfl⟩
  simpa [treeTraceOfState] using length_treeStatePath_le K s

/-- **Observation `proofs:treeremark` (`main.tex:375-378`)**: A tree-shaped Kripke structure with
`n` states has at most `n` traces. -/
theorem tree_card_traces_le {K : KripkeStructure} (hK : K.IsTreeShaped) :
    K.traces.Finite ∧ K.traces.ncard ≤ K.numStates := by
  rw [tree_traces_eq_extract hK]
  have heq : { t | ∃ w ∈ extractTreeTraces K, t = w.toTrace } =
      FinTrace.toTrace '' (extractTreeTraces K).toFinset := by
    ext t
    simp [eq_comm]
  rw [heq]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  calc
    (FinTrace.toTrace '' ((extractTreeTraces K).toFinset : Set FinTrace)).ncard
        ≤ (((extractTreeTraces K).toFinset : Finset FinTrace) : Set FinTrace).ncard :=
      Set.ncard_image_le (Finset.finite_toSet _)
    _ = (extractTreeTraces K).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (extractTreeTraces K).length := List.toFinset_card_le _
    _ ≤ K.numStates := extractTreeTraces_length_le K

/-! ### Polynomial-Time Certificate for `extractTreeTraces` -/

private theorem computableInPolyTime_treeParent :
    ComputableInPolyTime (fun p : KripkeStructure × ℕ ↦ treeParent p.1 p.2)
      (encPair encKripke encNat) encNat := by
  have hK := ComputableInPolyTime.fst encKripke encNat
  have hS := ComputableInPolyTime.snd encKripke encNat
  have hFind : ComputableInPolyTime
      (fun p : KripkeStructure × ℕ ↦
        p.1.edges.find? fun e ↦ decide (e.1 ≠ p.2) && decide (e.2 = p.2))
      (encPair encKripke encNat) (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput (computableInPolyTime_kripke_edges.comp hK) ?_
    have hKS := ComputableInPolyTime.fst (encPair encKripke encNat) (encPair encNat encNat)
    have hE := ComputableInPolyTime.snd (encPair encKripke encNat) (encPair encNat encNat)
    have hE1 := (ComputableInPolyTime.fst encNat encNat).comp hE
    have hE2 := (ComputableInPolyTime.snd encNat encNat).comp hE
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_ne hE1 (hS.comp hKS))
      (ComputableInPolyTime.decide_eq' hE2 (hS.comp hKS))
  have hMap : ComputableInPolyTime
      (fun p : KripkeStructure × ℕ ↦
        (p.1.edges.find? fun e ↦ decide (e.1 ≠ p.2) && decide (e.2 = p.2)).map Prod.fst)
      (encPair encKripke encNat) (encOption encNat) :=
    ComputableInPolyTime.optionMapWithInput hFind
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encKripke encNat) (encPair encNat encNat)))
  exact ComputableInPolyTime.optionGetDWithInput hMap (computableInPolyTime_kripke_init.comp hK)

private theorem computableInPolyTime_treePathStep :
    ComputableInPolyTime (fun p : KripkeStructure × List ℕ ↦ treePathStep p.1 p.2)
      (encPair encKripke (encList encNat)) (encList encNat) := by
  have hK := ComputableInPolyTime.fst encKripke (encList encNat)
  have hL := ComputableInPolyTime.snd encKripke (encList encNat)
  have hInit := computableInPolyTime_kripke_init.comp hK
  have hHead := ComputableInPolyTime.listHeadDWithInput hL hInit
  have hCond := ComputableInPolyTime.decide_eq' hHead hInit
  have hPar := computableInPolyTime_treeParent.comp (hK.prod hHead)
  exact (ComputableInPolyTime.ite hCond hL
    (ComputableInPolyTime.cons' hPar hL)).of_enc_eq fun p ↦ by
      simp only [treePathStep, Function.comp_apply, decide_eq_true_eq]

private theorem length_encNat_le_encKripke_of_mem_edges {K : KripkeStructure} {u v : ℕ}
    (h : (u, v) ∈ K.edges) : (encNat u).length ≤ (encKripke K).length := by
  have h1 : (encNat u).length ≤ (encPair encNat encNat (u, v)).length :=
    length_le_encPair_left encNat encNat (u, v)
  have h2 : (encPair encNat encNat (u, v)).length ≤
      (encList (encPair encNat encNat) K.edges).length := by
    clear h1
    generalize K.edges = es at h
    induction es with
    | nil => cases h
    | cons x xs ih =>
      simp only [List.mem_cons] at h
      simp only [encList_cons, List.length_append, length_frame]
      rcases h with rfl | hxs
      · omega
      · have := ih hxs; omega
  have h3 := length_le_encPair_left (encList (encPair encNat encNat))
    (encList (encList encNat)) (K.edges, K.labels)
  have h4 := length_le_encPair_right encNat
    (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
    (K.init, (K.edges, K.labels))
  exact h1.trans (h2.trans (h3.trans h4))

private theorem length_encNat_init_le_encKripke (K : KripkeStructure) :
    (encNat K.init).length ≤ (encKripke K).length :=
  length_le_encPair_left encNat _ (K.init, (K.edges, K.labels))

private theorem length_encNat_treeParent_le (K : KripkeStructure) (s : ℕ) :
    (encNat (treeParent K s)).length ≤ (encKripke K).length := by
  unfold treeParent
  cases hfind : K.edges.find? (fun e ↦ decide (e.1 ≠ s) && decide (e.2 = s)) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact length_encNat_init_le_encKripke K
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    exact length_encNat_le_encKripke_of_mem_edges (List.mem_of_find?_eq_some hfind)

/-- Polynomial-time computability of `treeStatePath`. -/
theorem computableInPolyTime_treeStatePath :
    ComputableInPolyTime (fun p : KripkeStructure × ℕ ↦ treeStatePath p.1 p.2)
      (encPair encKripke encUnary) (encList encNat) := by
  have hK := ComputableInPolyTime.fst encKripke encUnary
  have hS := ComputableInPolyTime.snd encKripke encUnary
  have hSB := ComputableInPolyTime.unary_to_binary.comp hS
  have hInitList : ComputableInPolyTime (fun p : KripkeStructure × ℕ ↦ [p.2])
      (encPair encKripke encUnary) (encList encNat) :=
    ComputableInPolyTime.cons' hSB (ComputableInPolyTime.const [])
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := Prod.fst) (count := fun p : KripkeStructure × ℕ ↦ p.1.numStates)
    (init := fun p : KripkeStructure × ℕ ↦ [p.2]) (step := treePathStep)
    hK (computableInPolyTime_kripke_numStates.comp hK) hInitList
    computableInPolyTime_treePathStep
    (growth := fun p : KripkeStructure × ℕ ↦ 2 * (encKripke p.1).length + 1) ?_ ?_
  · have hlen : PolyBounded (fun p : KripkeStructure × ℕ ↦ (encPair encKripke encUnary p).length)
        (fun p ↦ (encKripke p.1).length) :=
      PolyBounded.self.mono fun p ↦ length_le_encPair_left encKripke encUnary p
    exact (hlen.mul (.const 2)).add (.const 1) |>.mono fun p ↦ by omega
  · intro p l
    dsimp only [treePathStep]
    split_ifs
    · omega
    · simp only [encList_cons, List.length_append, length_frame]
      have := length_encNat_treeParent_le p.1 (l.headD p.1.init)
      omega

/-- Polynomial-time computability of `extractTreeTraces`. -/
theorem computableInPolyTime_extractTreeTraces :
    ComputableInPolyTime extractTreeTraces encKripke (encList encFinTrace) := by
  have he := computableInPolyTime_kripke_edges
  have hl := computableInPolyTime_kripke_labels
  have hnU := computableInPolyTime_kripke_numStates
  have hLeaves : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).filter fun s ↦ K.edges.contains (s, s))
      encKripke (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hnU) ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hSB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encKripke encUnary)
    exact ComputableInPolyTime.contains (he.comp hK) (hSB.prod hSB)
  refine ComputableInPolyTime.mapWithInput hLeaves ?_
  have hK := ComputableInPolyTime.fst encKripke encUnary
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_treeStatePath ?_
  have hP := ComputableInPolyTime.fst (encPair encKripke encUnary) encNat
  have hV := ComputableInPolyTime.snd (encPair encKripke encUnary) encNat
  have hV_clamped : ComputableInPolyTime
      (fun q : (KripkeStructure × ℕ) × ℕ ↦ min q.1.1.numStates q.2)
      (encPair (encPair encKripke encUnary) encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (hnU.comp (hK.comp hP)) hV
  have hGetD : ComputableInPolyTime
      (fun q : (KripkeStructure × ℕ) × ℕ ↦ q.1.1.labels.getD (min q.1.1.numStates q.2) [])
      (encPair (encPair encKripke encUnary) encNat) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (hl.comp (hK.comp hP)) hV_clamped []
  exact hGetD.of_enc_eq fun q ↦ by
    congr 1
    by_cases hlt : q.2 < q.1.1.labels.length
    · have hmin : min q.1.1.numStates q.2 = q.2 :=
        min_eq_right (by simpa [KripkeStructure.numStates_eq] using Nat.le_of_lt hlt)
      rw [hmin]
    · have hmin : min q.1.1.numStates q.2 = q.1.1.labels.length :=
        min_eq_left (by simpa [KripkeStructure.numStates_eq] using Nat.le_of_not_lt hlt)
      rw [hmin, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none le_rfl, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

/-! ### Acyclic Path Enumeration and Tree Unrolling -/

/-- One breadth-first expansion step extending non-leaf simple paths in `K` by one strict edge. -/
@[expose]
def acyclicPathsStep (K : KripkeStructure) (paths : List (List ℕ)) : List (List ℕ) :=
  paths.flatMap fun p ↦
    let last := p.getLastD K.init
    if K.edges.contains (last, last) then [p]
    else
      ((List.range K.numStates).filter fun v ↦
        decide (v ≠ last) && K.edges.contains (last, v)).map fun v ↦ p ++ [v]

/-- All root-to-leaf simple state-paths in an acyclic Kripke structure `K`. -/
@[expose]
def extractAcyclicPaths (K : KripkeStructure) : List (List ℕ) :=
  (acyclicPathsStep K)^[K.numStates] [[K.init]]

/-- All stuttering traces of an acyclic Kripke structure `K`. -/
@[expose]
def extractAcyclicTraces (K : KripkeStructure) : List FinTrace :=
  (extractAcyclicPaths K).map fun p ↦ p.map fun v ↦ K.labels.getD v []

/-- Unfolding characterization of `acyclicPathsStep`. -/
theorem acyclicPathsStep_eq (K : KripkeStructure) (paths : List (List ℕ)) :
    acyclicPathsStep K paths =
      paths.flatMap fun p ↦
        let last := p.getLastD K.init
        if K.edges.contains (last, last) then [p]
        else
          ((List.range K.numStates).filter fun v ↦
            decide (v ≠ last) && K.edges.contains (last, v)).map fun v ↦ p ++ [v] := rfl

/-- Unfolding characterization of `extractAcyclicPaths`. -/
theorem extractAcyclicPaths_eq (K : KripkeStructure) :
    extractAcyclicPaths K = (acyclicPathsStep K)^[K.numStates] [[K.init]] := rfl

/-- Unfolding characterization of `extractAcyclicTraces`. -/
theorem extractAcyclicTraces_eq (K : KripkeStructure) :
    extractAcyclicTraces K =
      (extractAcyclicPaths K).map fun p ↦ p.map fun v ↦ K.labels.getD v [] := rfl

private theorem mem_acyclicPaths_iter_iff {K : KripkeStructure} (hK : K.IsAcyclic) :
    ∀ k (q : List ℕ),
      q ∈ (acyclicPathsStep K)^[k] [[K.init]] ↔
        ∃ p : ℕ → ℕ, ∃ m ≤ k, K.IsPath p ∧
          (∀ i < m, K.StrictEdge (p i) (p (i + 1))) ∧
          (m < k → K.IsLeaf (p m)) ∧
          q = (List.range (m + 1)).map p := by
  intro k
  induction k with
  | zero =>
    intro q
    simp only [Function.iterate_zero, id_eq, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      obtain ⟨_, p, hp, _⟩ := hK.wellFormed.traces_nonempty
      refine ⟨p, 0, rfl, hp, fun i hi ↦ by omega, fun hlt ↦ by omega, ?_⟩
      simp [hp.1]
    · rintro ⟨p, m, rfl, hp, _, _, rfl⟩
      simp [hp.1]
  | succ k ih =>
    intro q
    rw [Function.iterate_succ_apply']
    simp only [acyclicPathsStep, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hq⟩
      obtain ⟨p, m, hmk, hp, hstrict, hleaf_lt, rfl⟩ := (ih r).mp hr
      have hlast : ((List.range (m + 1)).map p).getLastD K.init = p m := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by simp)]
        simp
      rw [hlast] at hq
      split_ifs at hq with hloop
      · simp only [List.mem_singleton] at hq
        rw [hq]
        refine ⟨p, m, by omega, hp, hstrict, fun _ ↦ ?_, rfl⟩
        have hpm_lt : p m < K.numStates := by
          cases m with
          | zero => rw [hp.1]; exact hK.1.1
          | succ m => exact (hK.1.2.1 _ (hp.2 m)).2
        exact ⟨hpm_lt, List.contains_iff_mem.mp hloop⟩
      · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, List.contains_iff_mem] at hq
        obtain ⟨v, ⟨hv_lt, hv_ne, hv_edge⟩, rfl⟩ := hq
        have hm_eq : m = k := by
          by_contra hne
          have hlf := hleaf_lt (by omega)
          exact hloop (List.contains_iff_mem.mpr hlf.2)
        rcases hm_eq with rfl
        -- Extend the prefix `[p 0, ..., p m, v]` to an infinite path in `K`.
        classical
        have hnext : ∀ s, s < K.numStates → ∃ s', s' < K.numStates ∧ (s, s') ∈ K.edges := by
          intro s hs
          obtain ⟨s', hs'⟩ := hK.1.2.2 s hs
          exact ⟨s', (hK.1.2.1 _ hs').2, hs'⟩
        let step : { s : ℕ // s < K.numStates } → { s : ℕ // s < K.numStates } :=
          fun s ↦ ⟨(hnext s.1 s.2).choose, (hnext s.1 s.2).choose_spec.1⟩
        let tail : ℕ → ℕ := fun j ↦ (step^[j] ⟨v, hv_lt⟩).1
        let p' : ℕ → ℕ := fun i ↦ if i ≤ m then p i else tail (i - (m + 1))
        have hp' : K.IsPath p' := by
          refine ⟨by simp [p', hp.1], fun i ↦ ?_⟩
          by_cases hi : i < m
          · simp only [p', show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceIte]
            exact hp.2 i
          · by_cases him : i = m
            · subst him
              simp only [p', le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, Nat.sub_self,
                tail, Function.iterate_zero, id_eq]
              exact hv_edge
            · simp only [p', show ¬ (i ≤ m) by omega, show ¬ (i + 1 ≤ m) by omega, ↓reduceIte]
              have hsub : i + 1 - (m + 1) = (i - (m + 1)) + 1 := by omega
              dsimp only [tail]
              rw [hsub, Function.iterate_succ_apply']
              exact (hnext _ (step^[i - (m + 1)] ⟨v, hv_lt⟩).2).choose_spec.2
        refine ⟨p', m + 1, le_rfl, hp', fun i hi ↦ ?_, fun hlt ↦ by omega, ?_⟩
        · by_cases him : i < m
          · simp only [p', show i ≤ m by omega, show i + 1 ≤ m by omega, ↓reduceIte]
            exact hstrict i him
          · have him' : i = m := by omega
            subst him'
            simp only [p', le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, Nat.sub_self,
              tail, Function.iterate_zero, id_eq]
            exact ⟨hv_edge, hv_ne.symm⟩
        · apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_append, List.length_map, List.length_range,
              List.length_singleton] at hj1
            by_cases hj : j ≤ m
            · rw [List.getElem_append_left (by simp; omega)]
              simp [p', hj]
            · have hjeq : j = m + 1 := by omega
              subst hjeq
              rw [List.getElem_append_right (by simp)]
              simp [p', tail]
    · rintro ⟨p, m, hmk, hp, hstrict, hleaf_lt, rfl⟩
      by_cases hlt : m ≤ k
      · refine ⟨(List.range (m + 1)).map p, (ih _).mpr
          ⟨p, m, hlt, hp, hstrict, fun h ↦ hleaf_lt (by omega), rfl⟩, ?_⟩
        have hlast : ((List.range (m + 1)).map p).getLastD K.init = p m := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by simp)]
          simp
        rw [hlast]
        have hlf : K.IsLeaf (p m) := hleaf_lt (by omega)
        rw [List.contains_iff_mem.mpr hlf.2]
        simp
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        refine ⟨(List.range (k + 1)).map p, (ih _).mpr
          ⟨p, k, le_rfl, hp, fun i hi ↦ hstrict i (by omega), fun h ↦ by omega, rfl⟩, ?_⟩
        have hlast : ((List.range (k + 1)).map p).getLastD K.init = p k := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by simp)]
          simp
        rw [hlast]
        have hst : K.StrictEdge (p k) (p (k + 1)) := hstrict k (by omega)
        have hnotloop : K.edges.contains (p k, p k) = false :=
          Bool.eq_false_iff.mpr fun h ↦
            hst.2 (hK.2.2 (p k) (List.contains_iff_mem.mp h) (p (k + 1)) hst.1).symm
        simp only [hnotloop, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
        refine ⟨p (k + 1), ⟨(hK.1.2.1 _ hst.1).2, hst.2.symm, hst.1⟩, ?_⟩
        simp [List.range_succ]

/-- Exact characterization of `K.traces` via `extractAcyclicTraces K` on acyclic structures. -/
theorem acyclic_traces_eq_extract {K : KripkeStructure} (hK : K.IsAcyclic) :
    K.traces = { t | ∃ w ∈ extractAcyclicTraces K, t = w.toTrace } := by
  ext t
  simp only [Set.mem_ofPred_eq, extractAcyclicTraces, extractAcyclicPaths, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨m, hm_lt, hleaf, hstrict, hconst⟩ := acyclic_path_eventually_leaf hK hp
    have hmem : (List.range (m + 1)).map p ∈ (acyclicPathsStep K)^[K.numStates] [[K.init]] :=
      (mem_acyclicPaths_iter_iff hK K.numStates _).mpr
        ⟨p, m, Nat.le_of_lt hm_lt, hp, hstrict, fun _ ↦ hleaf, rfl⟩
    refine ⟨((List.range (m + 1)).map p).map (fun v ↦ K.labels.getD v []), ⟨_, hmem, rfl⟩, ?_⟩
    funext i
    ext a
    simp only [KripkeStructure.mem_traceOfPath_iff, FinTrace.mem_toTrace_iff,
      List.length_map, List.length_range, Nat.add_sub_cancel]
    by_cases hi : i ≤ m
    · simp only [min_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < m + 1), Option.map_some, Option.getD_some]
    · simp only [min_eq_right (by omega : m ≤ i), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : m < m + 1), Option.map_some, Option.getD_some,
        hconst i (by omega)]
  · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨p, m, hm_le, hp, hstrict, hleaf_lt, rfl⟩ :=
      (mem_acyclicPaths_iter_iff hK K.numStates q).mp hq
    obtain ⟨m', hm'_lt, hleaf', hstrict', hconst'⟩ := acyclic_path_eventually_leaf hK hp
    have hmeq : m = m' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlf := hleaf_lt (by omega)
        have hst := hstrict' m hlt
        exact hst.2 (hK.2.2 (p m) hlf.2 (p (m + 1)) hst.1).symm
      · have hst := hstrict m' hgt
        exact hst.2 (hK.2.2 (p m') hleaf'.2 (p (m' + 1)) hst.1).symm
    subst hmeq
    refine ⟨p, hp, ?_⟩
    funext i
    ext a
    simp only [KripkeStructure.mem_traceOfPath_iff, FinTrace.mem_toTrace_iff,
      List.length_map, List.length_range, Nat.add_sub_cancel]
    by_cases hi : i ≤ m
    · simp only [min_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < m + 1), Option.map_some, Option.getD_some]
    · simp only [min_eq_right (by omega : m ≤ i), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : m < m + 1), Option.map_some, Option.getD_some,
        hconst' i (by omega)]

private theorem acyclicPaths_iter_inv (K : KripkeStructure) :
    ∀ k, ((acyclicPathsStep K)^[k] [[K.init]]).Nodup ∧
      ∀ p ∈ (acyclicPathsStep K)^[k] [[K.init]],
        p.length ≤ k + 1 ∧
        (K.edges.contains (p.getLastD K.init, p.getLastD K.init) = false → p.length = k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, fun p hp ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨hnodup, hlen⟩
    rw [Function.iterate_succ_apply']
    have hnodup' : (acyclicPathsStep K ((acyclicPathsStep K)^[k] [[K.init]])).Nodup := by
      unfold acyclicPathsStep
      rw [List.nodup_flatMap]
      refine ⟨fun p _ ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact List.nodup_singleton p
        · refine (List.nodup_range.filter _).map fun a b hab ↦ ?_
          simpa using hab
      · refine hnodup.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne q hq₁ hq₂ ↦ ?_
        dsimp only at hq₁ hq₂
        split_ifs at hq₁ hq₂ with h1 h2 h2
        · simp only [List.mem_singleton] at hq₁ hq₂
          exact hne (hq₁.symm.trans hq₂)
        · simp only [List.mem_singleton] at hq₁
          simp only [List.mem_map] at hq₂
          rcases hq₂ with ⟨v, _, hq₂⟩
          have h1le := (hlen p₁ hp₁).1
          have h2eq := (hlen p₂ hp₂).2 (Bool.eq_false_iff.mpr h2)
          have hlen_eq : p₁.length = (p₂ ++ [v]).length :=
            congrArg List.length (hq₁.symm.trans hq₂.symm)
          simp only [List.length_append, List.length_singleton] at hlen_eq
          omega
        · simp only [List.mem_singleton] at hq₂
          simp only [List.mem_map] at hq₁
          rcases hq₁ with ⟨v, _, hq₁⟩
          have h2le := (hlen p₂ hp₂).1
          have h1eq := (hlen p₁ hp₁).2 (Bool.eq_false_iff.mpr h1)
          have hlen_eq : (p₁ ++ [v]).length = p₂.length := congrArg List.length (hq₁.trans hq₂)
          simp only [List.length_append, List.length_singleton] at hlen_eq
          omega
        · simp only [List.mem_map] at hq₁ hq₂
          rcases hq₁ with ⟨v₁, _, rfl⟩
          rcases hq₂ with ⟨v₂, _, hq₂⟩
          exact hne (List.append_inj_left' hq₂.symm rfl)
    refine ⟨hnodup', fun q hq ↦ ?_⟩
    simp only [acyclicPathsStep, List.mem_flatMap] at hq
    rcases hq with ⟨p, hp, hq⟩
    split_ifs at hq with hloop
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨(hlen q hp).1.trans (Nat.le_succ _),
        fun hfalse ↦ by rw [hloop] at hfalse; cases hfalse⟩
    · simp only [List.mem_map] at hq
      rcases hq with ⟨v, _, rfl⟩
      have hpeq := (hlen p hp).2 (Bool.eq_false_iff.mpr hloop)
      exact ⟨by simp [hpeq], fun _ ↦ by simp [hpeq]⟩

/-- An acyclic Kripke structure with `n` states produces at most `2^n` extracted traces,
each of length at most `n`. -/
theorem extractAcyclicTraces_length_le {K : KripkeStructure} (hK : K.IsAcyclic) :
    (extractAcyclicTraces K).length ≤ 2 ^ K.numStates ∧
    ∀ w ∈ extractAcyclicTraces K, 1 ≤ w.length ∧ w.length ≤ K.numStates := by
  classical
  obtain ⟨τ, hτ⟩ := acyclic_exists_topoOrder hK
  have hnodup : (extractAcyclicPaths K).Nodup := (acyclicPaths_iter_inv K K.numStates).1
  have hpath_spec : ∀ q ∈ extractAcyclicPaths K,
      1 ≤ q.length ∧ q.length ≤ K.numStates ∧
      (∀ v ∈ q, v < K.numStates) ∧
      ∀ i j (hi : i < q.length) (hj : j < q.length), i < j → τ q[i] < τ q[j] := by
    intro q hq
    obtain ⟨p, m, hm_le, hp, hstrict, hleaf_lt, rfl⟩ :=
      (mem_acyclicPaths_iter_iff hK K.numStates q).mp hq
    obtain ⟨m', hm'_lt, hleaf', hstrict', _⟩ := acyclic_path_eventually_leaf hK hp
    have hmeq : m = m' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlf := hleaf_lt (by omega)
        have hst := hstrict' m hlt
        exact hst.2 (hK.2.2 (p m) hlf.2 (p (m + 1)) hst.1).symm
      · have hst := hstrict m' hgt
        exact hst.2 (hK.2.2 (p m') hleaf'.2 (p (m' + 1)) hst.1).symm
    subst hmeq
    refine ⟨by simp, by simp; omega, fun v hv ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · simp only [List.mem_map, List.mem_range] at hv
      rcases hv with ⟨idx, _, rfl⟩
      cases idx with
      | zero => rw [hp.1]; exact hK.1.1
      | succ idx => exact (hK.1.2.1 _ (hp.2 idx)).2
    · simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact hτ _ _ (hstrict i (by omega))
        · exact Nat.lt_trans (ih (by simp; omega) hlt (by omega)) (hτ _ _ (hstrict j (by omega)))
  have hinj : Set.InjOn List.toFinset ((extractAcyclicPaths K).toFinset : Set (List ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ hset
    simp only [Finset.mem_coe, List.mem_toFinset] at hq₁ hq₂
    have h1 := (hpath_spec q₁ hq₁).2.2.2
    have h2 := (hpath_spec q₂ hq₂).2.2.2
    have hnd1 : q₁.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (h1 a.1 b.1 a.2 b.2 hlt) (congrArg τ hab)
      · exact ne_of_gt (h1 b.1 a.1 b.2 a.2 hgt) (congrArg τ hab)
    have hnd2 : q₂.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (h2 a.1 b.1 a.2 b.2 hlt) (congrArg τ hab)
      · exact ne_of_gt (h2 b.1 a.1 b.2 a.2 hgt) (congrArg τ hab)
    have hlen_eq : q₁.length = q₂.length := by
      rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2, hset]
    apply List.ext_getElem hlen_eq
    intro i hi₁ hi₂
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hm1 : q₁[i] ∈ q₂ := by
        rw [← List.mem_toFinset, ← hset, List.mem_toFinset]
        exact List.getElem_mem hi₁
      have hm2 : q₂[i] ∈ q₁ := by
        rw [← List.mem_toFinset, hset, List.mem_toFinset]
        exact List.getElem_mem hi₂
      obtain ⟨j₂, hj₂, hj₂_eq⟩ := List.getElem_of_mem hm1
      obtain ⟨j₁, hj₁, hj₁_eq⟩ := List.getElem_of_mem hm2
      have hj₂_ge : i ≤ j₂ := by
        by_contra hlt
        have heq := ih j₂ (by omega) (by omega) hj₂
        rw [← heq] at hj₂_eq
        exact ne_of_lt (h1 j₂ i (by omega) hi₁ (by omega)) (congrArg τ hj₂_eq)
      have hj₁_ge : i ≤ j₁ := by
        by_contra hlt
        have heq := ih j₁ (by omega) hj₁ (by omega)
        rw [heq] at hj₁_eq
        exact ne_of_lt (h2 j₁ i (by omega) hi₂ (by omega)) (congrArg τ hj₁_eq)
      rcases Nat.eq_or_lt_of_le hj₂_ge with rfl | hj₂_gt
      · exact hj₂_eq.symm
      · rcases Nat.eq_or_lt_of_le hj₁_ge with rfl | hj₁_gt
        · exact hj₁_eq
        · have ht1 := h1 i j₁ hi₁ hj₁ hj₁_gt
          have ht2 := h2 i j₂ hi₂ hj₂ hj₂_gt
          rw [hj₁_eq] at ht1
          rw [hj₂_eq] at ht2
          omega
  have hsub : (extractAcyclicPaths K).toFinset.image List.toFinset ⊆
      (Finset.range K.numStates).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
    rw [List.mem_toFinset] at hq
    rw [Finset.mem_powerset]
    intro v hv
    rw [List.mem_toFinset] at hv
    exact Finset.mem_range.mpr ((hpath_spec q hq).2.2.1 v hv)
  have hcard : (extractAcyclicPaths K).length ≤ 2 ^ K.numStates := by
    calc
      (extractAcyclicPaths K).length = (extractAcyclicPaths K).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
      _ = ((extractAcyclicPaths K).toFinset.image List.toFinset).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range K.numStates).powerset.card := Finset.card_le_card hsub
      _ = 2 ^ K.numStates := by simp
  refine ⟨by simpa [extractAcyclicTraces] using hcard, fun w hw ↦ ?_⟩
  rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
  simpa using ⟨(hpath_spec q hq).1, (hpath_spec q hq).2.1⟩

/-- Helper recursively assigning disjoint state intervals starting at `nextId` for each branch of
`treeOfFinTraces`. -/
@[expose]
def treeOfFinTracesBuild (nextId : ℕ) : List FinTrace → List (ℕ × ℕ) × List (List ℕ)
  | [] => ([], [])
  | b :: bs =>
    let m := b.length
    let chainEdges : List (ℕ × ℕ) :=
      (0, nextId) ::
      ((List.range (m - 1)).map fun j ↦ (nextId + j, nextId + j + 1)) ++
      [(nextId + (m - 1), nextId + (m - 1))]
    let (restEdges, restLabels) := treeOfFinTracesBuild (nextId + m) bs
    (chainEdges ++ restEdges, b ++ restLabels)

/-- Unroll an acyclic Kripke structure `K` into a tree-shaped Kripke structure (Section 4):
a fresh root `0` (labeled with `L(s₀)`) branches to one linear chain per trace of `K`.
(When a trace has length `1`, i.e. `[L(s₀)]`, we pad it to length `2` repeating `L(s₀)` so every
branch starts strictly below the root `0` and has identical infinite trace!) -/
@[expose]
def treeOfFinTraces (initLabel : List ℕ) (traces : List FinTrace) : KripkeStructure :=
  let branches : List FinTrace := traces.map fun w ↦
    match w with
    | [] => [initLabel]
    | [_] => [initLabel]
    | _ :: rest => rest
  let (edges, labels) := treeOfFinTracesBuild 1 branches
  if branches.isEmpty then ⟨0, [(0, 0)], [initLabel]⟩
  else ⟨0, edges, initLabel :: labels⟩

end Papers.arxiv_2601_12361
