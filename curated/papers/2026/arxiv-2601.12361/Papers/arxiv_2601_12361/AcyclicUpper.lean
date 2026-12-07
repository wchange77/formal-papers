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

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2601_12361.FixpointEval
public import Papers.arxiv_2601_12361.StructureCheck
public import Papers.arxiv_2601_12361.Traces
import CslibFrontier.Computability.Circuit.Boolean.Tseitin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Powerset

/-!
# Exponential-Time Upper Bound and Unit Propagation for Acyclic Structures (Section 4)

This module establishes two reusable components shared by Section 4 (`EXP`-completeness of
`MC[Fixpoint, Acyclic]`) and Section 6 (`EXPH`-completeness of `MC[Hyper²LTL, Acyclic]`):

1. **Bounded acyclic trace extraction & `EXP` upper bound** (**Lemma `proofs:fpexpcomplete:inexp`**,
   `main.tex:520-529`): truncating `acyclicPathsStep` at a unary budget `B` yields a
   polynomial-time function `extractAcyclicTracesBounded (K, B)` that agrees identically with
   `extractAcyclicTraces K` whenever `K.IsAcyclic` and `2 ^ K.numStates ≤ B`. Evaluating a fixed
   `FpFormula` via `evalFpClosed` on `B = 2 ^ (encKripke K).length` places `MCFixpointAcyclic φ`
   in `E ⊆ EXP`.
2. **Soundness and completeness of 3-CNF unit propagation on `Tableau.succinctCNF`**: for a
   deterministic multi-tape Turing machine tableau with all inputs fixed (`n = x.length < 2 * T`),
   `Tableau.succinctCNF tm x x.length T` is satisfiable if and only if the least fixpoint `upLfp`
   of 3-clause unit propagation contains no complementary pair `(v, true)` and `(v, false)`.

## Main definitions

* `extractAcyclicPathsBounded`, `extractAcyclicTracesBounded`: unary-budget acyclic trace
  extraction.
* `upStep`, `upLfp`: monotone 3-CNF unit-propagation operator and its least fixpoint.

## Main results

* `extractAcyclicTracesBounded_eq_of_acyclic`: exactness of `extractAcyclicTracesBounded` for
  `2 ^ K.numStates ≤ B`.
* `computableInPolyTime_extractAcyclicTracesBounded`: polynomial-time computability in `(K, B)`
  with `B` in unary.
* `mem_E_of_computableInPolyTime_pad`, `mem_EXP_of_computableInPolyTime_pad`: generic exponential
  padding criterion for `E` and `EXP`.
* `mcFixpointAcyclic_mem_EXP`: **Lemma `proofs:fpexpcomplete:inexp`**
  (`MC[Fixpoint, Acyclic] ∈ EXP`).
* `satisfiable_succinctCNF_iff_upLfp_consistent`: exact soundness and completeness of unit
  propagation on `Tableau.succinctCNF tm x x.length T`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL
open Turing MultiTapeTM

/-! ### Bounded Acyclic Trace Extraction -/

/-- One step of acyclic path enumeration truncated to at most `B` paths. -/
@[expose]
def acyclicPathsStepBounded (K : KripkeStructure) (B : ℕ) (paths : List (List ℕ)) :
    List (List ℕ) :=
  (acyclicPathsStep K paths).take B

/-- Enumerate root-to-leaf state paths of `K` within a path-count budget `B`. -/
@[expose]
def extractAcyclicPathsBounded (K : KripkeStructure) (B : ℕ) : List (List ℕ) :=
  (acyclicPathsStepBounded K B)^[K.numStates] [[K.init]]

/-- Enumerate stuttering traces of `K` within a path-count budget `B`. -/
@[expose]
def extractAcyclicTracesBounded (K : KripkeStructure) (B : ℕ) : List FinTrace :=
  (extractAcyclicPathsBounded K B).map fun p ↦ p.map fun v ↦ K.labels.getD v []

private theorem length_encList_ge_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

/-- The number of states of `K` is bounded by its binary encoding length. -/
theorem numStates_le_length_encKripke (K : KripkeStructure) :
    K.numStates ≤ (encKripke K).length := by
  have h1 : K.labels.length ≤ (encList (encList encNat) K.labels).length :=
    length_encList_ge_length (encList encNat) K.labels
  have h2 := length_le_encPair_right (encList (encPair encNat encNat)) (encList (encList encNat))
    (K.edges, K.labels)
  have h3 := length_le_encPair_right encNat
    (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))
    (K.init, (K.edges, K.labels))
  exact h1.trans (h2.trans h3)

private theorem acyclicPathsStep_nodup_and_card_le {K : KripkeStructure} (hK : K.IsAcyclic) :
    ∀ k, ((acyclicPathsStep K)^[k] [[K.init]]).Nodup ∧
      ((acyclicPathsStep K)^[k] [[K.init]]).length ≤ 2 ^ K.numStates := by
  obtain ⟨τ, hτ⟩ := acyclic_exists_topoOrder hK
  have hlen_le : ∀ n r, r ∈ (acyclicPathsStep K)^[n] [[K.init]] →
      r ≠ [] ∧ r.length ≤ n + 1 ∧
        (r.length ≤ n → K.edges.contains (r.getLastD K.init, r.getLastD K.init) = true) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hr
      subst hr
      exact ⟨List.cons_ne_nil _ _, le_rfl, fun h ↦ by simp at h⟩
    | succ n ihn =>
      intro r hr
      rw [Function.iterate_succ_apply'] at hr
      simp only [acyclicPathsStep_eq, List.mem_flatMap] at hr
      rcases hr with ⟨r₀, hr₀, hr'⟩
      have ⟨hne₀, h1, h2⟩ := ihn r₀ hr₀
      split_ifs at hr' with hl
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact ⟨hne₀, by omega, fun _ ↦ hl⟩
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hr'
        rcases hr' with ⟨w, _, rfl⟩
        have hr₀_eq : r₀.length = n + 1 := by
          by_contra hne'
          exact absurd (h2 (by omega)) hl
        exact ⟨by simp, by simp [hr₀_eq], fun h ↦ by simp [hr₀_eq] at h⟩
  have hnodup : ∀ k, ((acyclicPathsStep K)^[k] [[K.init]]).Nodup := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine List.nodup_flatMap.mpr ⟨fun p _ ↦ ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact List.nodup_singleton p
        · exact ((List.nodup_range.filter _).map fun a b hab ↦ by
            have := List.append_inj_right' hab rfl
            simpa using this)
      · refine ih.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne ↦ ?_
        rw [Function.onFun, List.disjoint_left]
        intro q hq₁ hq₂
        dsimp only at hq₁ hq₂
        split_ifs at hq₁ with hl₁
        · rw [List.mem_singleton] at hq₁
          split_ifs at hq₂ with hl₂
          · rw [List.mem_singleton] at hq₂
            exact hne (hq₁.symm.trans hq₂)
          · simp only [List.mem_map, List.mem_filter, List.mem_range] at hq₂
            rcases hq₂ with ⟨v, _, hp₂v⟩
            have h1 := (hlen_le k p₁ hp₁).2.1
            have h2 := hlen_le k p₂ hp₂
            have hp₂_eq : p₂.length = k + 1 := by
              by_contra hne'
              exact absurd (h2.2.2 (by omega)) hl₂
            have heq : p₁ = p₂ ++ [v] := hq₁.symm.trans hp₂v.symm
            rw [heq, List.length_append, List.length_singleton] at h1
            omega
        · split_ifs at hq₂ with hl₂
          · rw [List.mem_singleton] at hq₂
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hq₁
            rcases hq₁ with ⟨v, _, hp₁v⟩
            have h1 := hlen_le k p₁ hp₁
            have h2 := (hlen_le k p₂ hp₂).2.1
            have hp₁_eq : p₁.length = k + 1 := by
              by_contra hne'
              exact absurd (h1.2.2 (by omega)) hl₁
            have heq : p₂ = p₁ ++ [v] := hq₂.symm.trans hp₁v.symm
            rw [heq, List.length_append, List.length_singleton] at h2
            omega
          · simp only [List.mem_map] at hq₁ hq₂
            rcases hq₁ with ⟨v₁, _, hq₁⟩
            rcases hq₂ with ⟨v₂, _, hq₂⟩
            exact hne (List.append_inj_left' (hq₁.trans hq₂.symm) rfl)
  have hpath_props : ∀ k q, q ∈ (acyclicPathsStep K)^[k] [[K.init]] →
      (∀ v ∈ q, v < K.numStates) ∧
      (∀ i j (hi : i < q.length) (hj : j < q.length), i < j → τ q[i] < τ q[j]) := by
    intro k
    induction k with
    | zero =>
      intro q hq
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hq
      subst hq
      exact ⟨fun v hv ↦ by simp only [List.mem_singleton] at hv; subst hv; exact hK.1.1,
        fun i j hi hj hij ↦ by simp at hi hj; omega⟩
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      simp only [acyclicPathsStep_eq, List.mem_flatMap] at hq
      rcases hq with ⟨r, hr, hq'⟩
      have ⟨hr_lt, hr_mono⟩ := ih r hr
      split_ifs at hq' with hloop
      · rw [List.mem_singleton] at hq'; subst hq'
        exact ⟨hr_lt, hr_mono⟩
      · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, List.contains_iff_mem] at hq'
        rcases hq' with ⟨v, ⟨hv_lt, hv_ne, hv_edge⟩, rfl⟩
        have hr_ne : r ≠ [] := (hlen_le k r hr).1
        have hlast_eq : r.getLastD K.init = r[r.length - 1]'(by
            cases r with | nil => contradiction | cons _ _ => simp) := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
          have hpos : 0 < r.length := List.length_pos_of_ne_nil hr_ne
          rw [List.getElem?_eq_getElem (by omega)]; rfl
        have hstrict : K.StrictEdge (r[r.length - 1]'(by
            have := List.length_pos_of_ne_nil hr_ne; omega)) v :=
          ⟨hlast_eq ▸ hv_edge, fun h ↦ hv_ne (hlast_eq ▸ h.symm)⟩
        have hτlast := hτ _ _ hstrict
        refine ⟨fun w hw ↦ ?_, fun i j hi hj hij ↦ ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hr_lt w hw
          · exact hv_lt
        · simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hjr : j < r.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hjr]
            exact hr_mono i j (by omega) hjr hij
          · have hjeq : j = r.length := by omega
            subst hjeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_singleton]
            by_cases hir : i = r.length - 1
            · subst hir; exact hτlast
            · exact Nat.lt_trans (hr_mono i (r.length - 1) (by omega) (by omega) (by omega)) hτlast
  intro k
  refine ⟨hnodup k, ?_⟩
  have hinj : Set.InjOn List.toFinset
      (((acyclicPathsStep K)^[k] [[K.init]]).toFinset : Set (List ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ hset
    simp only [Finset.mem_coe, List.mem_toFinset] at hq₁ hq₂
    have h1 := (hpath_props k q₁ hq₁).2
    have h2 := (hpath_props k q₂ hq₂).2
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
        rw [← List.mem_toFinset, ← hset, List.mem_toFinset]; exact List.getElem_mem hi₁
      have hm2 : q₂[i] ∈ q₁ := by
        rw [← List.mem_toFinset, hset, List.mem_toFinset]; exact List.getElem_mem hi₂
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
          rw [hj₁_eq] at ht1; rw [hj₂_eq] at ht2; omega
  have hsub : (((acyclicPathsStep K)^[k] [[K.init]]).toFinset).image List.toFinset ⊆
      (Finset.range K.numStates).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
    rw [List.mem_toFinset] at hq
    rw [Finset.mem_powerset]
    intro v hv
    rw [List.mem_toFinset] at hv
    exact Finset.mem_range.mpr ((hpath_props k q hq).1 v hv)
  calc
    ((acyclicPathsStep K)^[k] [[K.init]]).length
        = ((acyclicPathsStep K)^[k] [[K.init]]).toFinset.card :=
          (List.toFinset_card_of_nodup (hnodup k)).symm
    _ = (((acyclicPathsStep K)^[k] [[K.init]]).toFinset.image List.toFinset).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range K.numStates).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ K.numStates := by simp

/-- On any acyclic structure `K` with `2 ^ K.numStates ≤ B`, bounded extraction matches
`extractAcyclicTraces K` identically. -/
theorem extractAcyclicTracesBounded_eq_of_acyclic {K : KripkeStructure} (hK : K.IsAcyclic)
    {B : ℕ} (hB : 2 ^ K.numStates ≤ B) :
    extractAcyclicTracesBounded K B = extractAcyclicTraces K := by
  have hpaths : ∀ k, (acyclicPathsStepBounded K B)^[k] [[K.init]] =
      (acyclicPathsStep K)^[k] [[K.init]] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [acyclicPathsStepBounded]
      have hlen := (acyclicPathsStep_nodup_and_card_le hK (k + 1)).2
      rw [Function.iterate_succ_apply'] at hlen
      exact List.take_of_length_le (hlen.trans hB)
  simp only [extractAcyclicTracesBounded, extractAcyclicTraces_eq, extractAcyclicPaths_eq,
    extractAcyclicPathsBounded, hpaths]

private theorem getLastD_eq_reverse_headD (l : List ℕ) (d : ℕ) :
    l.getLastD d = l.reverse.headD d := by
  cases l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x => simp

private theorem computableInPolyTime_acyclicPathsStepBounded :
    ComputableInPolyTime
      (fun p : (KripkeStructure × ℕ) × List (List ℕ) ↦
        acyclicPathsStepBounded p.1.1 p.1.2 p.2)
      (encPair (encPair encKripke encUnary) (encList (encList encNat)))
      (encList (encList encNat)) := by
  have hKB := ComputableInPolyTime.fst (encPair encKripke encUnary) (encList (encList encNat))
  have hPs := ComputableInPolyTime.snd (encPair encKripke encUnary) (encList (encList encNat))
  have hK := (ComputableInPolyTime.fst encKripke encUnary).comp hKB
  have hB := (ComputableInPolyTime.snd encKripke encUnary).comp hKB
  have hStep : ComputableInPolyTime
      (fun p : (KripkeStructure × ℕ) × List (List ℕ) ↦ acyclicPathsStep p.1.1 p.2)
      (encPair (encPair encKripke encUnary) (encList (encList encNat)))
      (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hPs ?_
    have hOuter := ComputableInPolyTime.fst
      (encPair (encPair encKripke encUnary) (encList (encList encNat))) (encList encNat)
    have hP := ComputableInPolyTime.snd
      (encPair (encPair encKripke encUnary) (encList (encList encNat))) (encList encNat)
    have hK' := hK.comp hOuter
    have hEdges := computableInPolyTime_kripke_edges.comp hK'
    have hInit := computableInPolyTime_kripke_init.comp hK'
    have hNumU := computableInPolyTime_kripke_numStates.comp hK'
    have hLast : ComputableInPolyTime
        (fun q : ((KripkeStructure × ℕ) × List (List ℕ)) × List ℕ ↦
          q.2.getLastD q.1.1.1.init)
        (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
          (encList encNat)) encNat := by
      have hRev := (ComputableInPolyTime.listReverse encNat).comp hP
      exact (ComputableInPolyTime.listHeadDWithInput hRev hInit).of_enc_eq fun q ↦
        congrArg encNat (getLastD_eq_reverse_headD _ _)
    have hLoop := ComputableInPolyTime.contains hEdges (hLast.prod hLast)
    have hSing := ComputableInPolyTime.cons' hP (ComputableInPolyTime.const [])
    have hSuccs : ComputableInPolyTime
        (fun q : ((KripkeStructure × ℕ) × List (List ℕ)) × List ℕ ↦
          ((List.range q.1.1.1.numStates).filter fun v ↦
            decide (v ≠ q.2.getLastD q.1.1.1.init) &&
              q.1.1.1.edges.contains (q.2.getLastD q.1.1.1.init, v)).map fun v ↦ q.2 ++ [v])
        (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
          (encList encNat)) (encList (encList encNat)) := by
      have hFilt : ComputableInPolyTime
          (fun q : ((KripkeStructure × ℕ) × List (List ℕ)) × List ℕ ↦
            (List.range q.1.1.1.numStates).filter fun v ↦
              decide (v ≠ q.2.getLastD q.1.1.1.init) &&
                q.1.1.1.edges.contains (q.2.getLastD q.1.1.1.init, v))
          (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
            (encList encNat)) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp hNumU) ?_
        have hQ := ComputableInPolyTime.fst
          (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
            (encList encNat)) encUnary
        have hVU := ComputableInPolyTime.snd
          (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
            (encList encNat)) encUnary
        have hVB := ComputableInPolyTime.unary_to_binary.comp hVU
        have hNe := ComputableInPolyTime.decide_ne hVB (hLast.comp hQ)
        have hHas := ComputableInPolyTime.contains (hEdges.comp hQ)
          ((hLast.comp hQ).prod hVB)
        exact (ComputableInPolyTime.bool_and' hNe hHas).of_enc_eq fun _ ↦ rfl
      refine ComputableInPolyTime.mapWithInput hFilt ?_
      have hQ := ComputableInPolyTime.fst
        (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
          (encList encNat)) encUnary
      have hVB := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd
          (encPair (encPair (encPair encKripke encUnary) (encList (encList encNat)))
            (encList encNat)) encUnary)
      exact (ComputableInPolyTime.listAppend encNat).comp
        ((hP.comp hQ).prod (ComputableInPolyTime.cons' hVB (ComputableInPolyTime.const [])))
    exact (ComputableInPolyTime.ite' hLoop hSing hSuccs).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.listTakeWithInput hStep hB).of_enc_eq fun _ ↦ rfl

private theorem length_encNat_le_self_of_lt {v N : ℕ} (hv : v < N) :
    (encNat v).length ≤ N := by
  have h1 : (encNat v).length ≤ v := by
    induction v using Nat.binaryRec with
    | zero => simp [encNat_apply]
    | bit b n ih =>
      by_cases hn : n = 0
      · subst hn; cases b <;> simp [encNat_apply]
      · have hlen : (encNat (Nat.bit b n)).length = (encNat n).length + 1 := by
          simp [encNat_apply, Nat.bits_append_bit _ _ (fun h ↦ absurd h hn)]
        have hbit : Nat.bit b n = 2 * n + b.toNat := by cases b <;> simp [Nat.bit]
        have : 1 ≤ n := Nat.pos_of_ne_zero hn
        omega
  omega

private theorem length_encList_le_of_all {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

/-- Polynomial-time computability of `extractAcyclicTracesBounded` in `(K, B)` with `B` in unary. -/
theorem computableInPolyTime_extractAcyclicTracesBounded :
    ComputableInPolyTime
      (fun p : KripkeStructure × ℕ ↦ extractAcyclicTracesBounded p.1 p.2)
      (encPair encKripke encUnary) (encList encFinTrace) := by
  have hK := ComputableInPolyTime.fst encKripke encUnary
  have hInitList : ComputableInPolyTime (fun p : KripkeStructure × ℕ ↦ [[p.1.init]])
      (encPair encKripke encUnary) (encList (encList encNat)) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.cons' (computableInPolyTime_kripke_init.comp hK)
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hPaths : ComputableInPolyTime
      (fun p : KripkeStructure × ℕ ↦ extractAcyclicPathsBounded p.1 p.2)
      (encPair encKripke encUnary) (encList (encList encNat)) := by
    refine ComputableInPolyTime.iterateWith
      (par := fun p : KripkeStructure × ℕ ↦ p)
      (count := fun p : KripkeStructure × ℕ ↦ p.1.numStates)
      (init := fun p : KripkeStructure × ℕ ↦ [[p.1.init]])
      (step := fun p ps ↦ acyclicPathsStepBounded p.1 p.2 ps)
      ComputableInPolyTime.id'
      (computableInPolyTime_kripke_numStates.comp hK)
      hInitList
      computableInPolyTime_acyclicPathsStepBounded
      (bound := fun p ↦
        (p.2 + 1) * (2 * ((p.1.numStates + 1) * (2 * (encKripke p.1).length + 1)) + 1))
      ?_ ?_
    · have hL : PolyBounded (fun p : KripkeStructure × ℕ ↦ (encPair encKripke encUnary p).length)
          (fun p ↦ (encKripke p.1).length) :=
        PolyBounded.self.mono fun p ↦ length_le_encPair_left encKripke encUnary p
      have hB : PolyBounded (fun p : KripkeStructure × ℕ ↦ (encPair encKripke encUnary p).length)
          (fun p ↦ p.2) :=
        PolyBounded.self.mono fun p ↦ by
          have h := length_le_encPair_right encKripke encUnary p
          rwa [encUnary_apply, List.length_replicate] at h
      have hN : PolyBounded (fun p : KripkeStructure × ℕ ↦ (encPair encKripke encUnary p).length)
          (fun p ↦ p.1.numStates) :=
        hL.mono fun p ↦ numStates_le_length_encKripke p.1
      exact (hB.add (PolyBounded.const 1)).mul
        (((PolyBounded.const 2).mul
          ((hN.add (PolyBounded.const 1)).mul
            (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1))
    · intro p i hi
      have hinv : ∀ j,
          let ps := (acyclicPathsStepBounded p.1 p.2)^[j] [[p.1.init]]
          ps.length ≤ p.2 + 1 ∧
          ∀ q ∈ ps, q.length ≤ j + 1 ∧ ∀ v ∈ q, (encNat v).length ≤ (encKripke p.1).length := by
        intro j
        induction j with
        | zero =>
          refine ⟨by simp, fun q hq ↦ ?_⟩
          simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hq
          subst hq
          refine ⟨by simp, fun v hv ↦ ?_⟩
          simp only [List.mem_singleton] at hv
          subst hv
          exact length_le_encPair_left encNat _ (p.1.init, (p.1.edges, p.1.labels))
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          dsimp only [acyclicPathsStepBounded]
          refine ⟨(List.length_take_le _ _).trans (by omega), fun q hq ↦ ?_⟩
          have hq' := List.mem_of_mem_take hq
          simp only [acyclicPathsStep_eq, List.mem_flatMap] at hq'
          rcases hq' with ⟨r, hr, hq''⟩
          have ⟨hr_len, hr_enc⟩ := ih.2 r hr
          split_ifs at hq''
          · rw [List.mem_singleton] at hq''; subst hq''
            exact ⟨by omega, hr_enc⟩
          · simp only [List.mem_map, List.mem_filter, List.mem_range] at hq''
            rcases hq'' with ⟨v, ⟨hv_lt, _⟩, rfl⟩
            refine ⟨by simp; omega, fun w hw ↦ ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · exact hr_enc w hw
            · exact (length_encNat_le_self_of_lt hv_lt).trans
                (numStates_le_length_encKripke p.1)
      have ⟨hlen, hqall⟩ := hinv i
      have hinner : ∀ q ∈ (acyclicPathsStepBounded p.1 p.2)^[i] [[p.1.init]],
          (encList encNat q).length ≤
            (p.1.numStates + 1) * (2 * (encKripke p.1).length + 1) := by
        intro q hq
        have ⟨hql, hqv⟩ := hqall q hq
        exact (length_encList_le_of_all encNat q (encKripke p.1).length hqv).trans
          (Nat.mul_le_mul_right _ (by omega))
      exact (length_encList_le_of_all (encList encNat) _ _ hinner).trans
        (Nat.mul_le_mul_right _ hlen)
  -- Map each state path to its label sequence (`FinTrace`).
  refine ComputableInPolyTime.mapWithInput hPaths ?_
  have hOuter := ComputableInPolyTime.fst (encPair encKripke encUnary) (encList encNat)
  have hPath := ComputableInPolyTime.snd (encPair encKripke encUnary) (encList encNat)
  refine ComputableInPolyTime.mapWithInput hPath ?_
  have hQ := ComputableInPolyTime.fst
    (encPair (encPair encKripke encUnary) (encList encNat)) encNat
  have hV := ComputableInPolyTime.snd
    (encPair (encPair encKripke encUnary) (encList encNat)) encNat
  have hK' := hK.comp (hOuter.comp hQ)
  have hV_clamped := ComputableInPolyTime.binary_min_unary'
    (computableInPolyTime_kripke_numStates.comp hK') hV
  have hGetD := ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_kripke_labels.comp hK') hV_clamped []
  exact hGetD.of_enc_eq fun q ↦ congrArg (encList encNat) <| by
    simp only [Function.comp_apply]
    by_cases hlt : q.2 < q.1.1.1.labels.length
    · rw [min_eq_right (by simpa [KripkeStructure.numStates_eq] using Nat.le_of_lt hlt)]
    · rw [min_eq_left (by simpa [KripkeStructure.numStates_eq] using Nat.le_of_not_lt hlt)]
      simp only [KripkeStructure.numStates_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none le_rfl, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

/-! ### Generic Exponential Padding and Lemma `proofs:fpexpcomplete:inexp` -/

/-- Generic exponential padding criterion for `E`: if `Ψ (a, B)` is computable in polynomial time
with `B` in unary, then `{ a | Ψ (a, 2 ^ (enc a).length) = true } ∈ E enc`. -/
theorem mem_E_of_computableInPolyTime_pad {α : Type} {enc : α ↪ List Bool}
    {Ψ : α × ℕ → Bool}
    (hΨ : ComputableInPolyTime Ψ (encPair enc encUnary) encBool) :
    { a : α | Ψ (a, 2 ^ (enc a).length) = true } ∈ E enc := by
  obtain ⟨C, D, h⟩ := hΨ.exists_computableInO_pad (ComputableInPolyTime.encoding_length enc)
  refine mem_E_iff.mpr ⟨2 * D, DTIME_mono_of_le_mul_add (C := C) (fun _ ↦ le_rfl)
    (setOf_mem_DTIME_of_computableInO (t := fun n ↦ C * 2 ^ (2 * D * n) + C) h fun a ↦ ?_)⟩
  calc
    C * 2 ^ (D * (enc a).length) * ((enc a).length + 1) ^ D
        ≤ C * 2 ^ (D * (enc a).length) * (2 ^ (enc a).length) ^ D := by
          gcongr
          exact Nat.lt_two_pow_self
    _ = C * 2 ^ (2 * D * (enc a).length) := by ring
    _ ≤ C * 2 ^ (2 * D * (enc a).length) + C := Nat.le_add_right _ _

/-- Generic exponential padding criterion for `EXP`. -/
theorem mem_EXP_of_computableInPolyTime_pad {α : Type} {enc : α ↪ List Bool}
    {Ψ : α × ℕ → Bool}
    (hΨ : ComputableInPolyTime Ψ (encPair enc encUnary) encBool) :
    { a : α | Ψ (a, 2 ^ (enc a).length) = true } ∈ EXP enc :=
  E_subset_EXP (mem_E_of_computableInPolyTime_pad hΨ)

/-- **Lemma `proofs:fpexpcomplete:inexp`** (`main.tex:520-529`): For every Fixpoint Hyper²LTL_fp
formula `φ`, `MC[Fixpoint, Acyclic]` belongs to `EXP`. -/
theorem mcFixpointAcyclic_mem_EXP (φ : FpFormula) :
    MCFixpointAcyclic φ ∈ EXP encKripke := by
  let Ψ : KripkeStructure × ℕ → Bool := fun p ↦
    isAcyclicBool p.1 && evalFpClosed (extractAcyclicTracesBounded p.1 p.2) φ
  have hΨ : ComputableInPolyTime Ψ (encPair encKripke encUnary) encBool :=
    (ComputableInPolyTime.bool_and'
      (computableInPolyTime_isAcyclicBool.comp (ComputableInPolyTime.fst encKripke encUnary))
      ((computableInPolyTime_evalFpClosed φ).comp
        computableInPolyTime_extractAcyclicTracesBounded)).of_enc_eq fun _ ↦ rfl
  have hEq : MCFixpointAcyclic φ = { K | Ψ (K, 2 ^ (encKripke K).length) = true } := by
    ext K
    simp only [mem_mcFixpointAcyclic_iff, Set.mem_ofPred_eq, Ψ, Bool.and_eq_true,
      isAcyclicBool_eq_true_iff]
    refine and_congr_right fun hAcyc ↦ ?_
    have hB : 2 ^ K.numStates ≤ 2 ^ (encKripke K).length :=
      Nat.pow_le_pow_right (by omega) (numStates_le_length_encKripke K)
    rw [extractAcyclicTracesBounded_eq_of_acyclic hAcyc hB, evalFpClosed_eq_true_iff,
      FpFormula.models_iff, acyclic_traces_eq_extract hAcyc]
    exact Iff.symm Iff.rfl
  rw [hEq]
  exact mem_EXP_of_computableInPolyTime_pad hΨ

/-! ### Soundness and Completeness of 3-CNF Unit Propagation on `Tableau.succinctCNF` -/

/-- Flip the polarity of a literal. -/
@[expose]
def flipLit (l : Literal ℕ) : Literal ℕ := (l.1, !l.2)

/-- Evaluation of `flipLit` on a variable-polarity pair. -/
theorem flipLit_apply (l : Literal ℕ) : flipLit l = (l.1, !l.2) := rfl

/-- One step of 3-literal unit propagation on a CNF formula: a literal `l` is derived when some
3-literal clause `[l₀, l₁, l₂] ∈ cnf` has one literal equal to `l` and each of the other two
either equal to `l` or negated in `U`. -/
@[expose]
def upStep (cnf : CNF ℕ) (U : Set (ℕ × Bool)) : Set (ℕ × Bool) :=
  { l | ∃ l₀ l₁ l₂, [l₀, l₁, l₂] ∈ cnf ∧
    ((l = l₀ ∧ (l₁ = l ∨ flipLit l₁ ∈ U) ∧ (l₂ = l ∨ flipLit l₂ ∈ U)) ∨
     (l = l₁ ∧ (l₀ = l ∨ flipLit l₀ ∈ U) ∧ (l₂ = l ∨ flipLit l₂ ∈ U)) ∨
     (l = l₂ ∧ (l₀ = l ∨ flipLit l₀ ∈ U) ∧ (l₁ = l ∨ flipLit l₁ ∈ U))) }

/-- Monotonicity of `upStep cnf`. -/
theorem upStep_mono (cnf : CNF ℕ) : Monotone (upStep cnf) := by
  intro U₁ U₂ hU l hl
  rcases hl with ⟨l₀, l₁, l₂, hmem, hcase⟩
  refine ⟨l₀, l₁, l₂, hmem, ?_⟩
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; exact ⟨h0, h1.imp_right fun h ↦ hU h, h2.imp_right fun h ↦ hU h⟩
  · right; left; exact ⟨h0, h1.imp_right fun h ↦ hU h, h2.imp_right fun h ↦ hU h⟩
  · right; right; exact ⟨h0, h1.imp_right fun h ↦ hU h, h2.imp_right fun h ↦ hU h⟩

/-- Least fixpoint of 3-CNF unit propagation (defined as the countable union of finite iterates). -/
@[expose]
def upLfp (cnf : CNF ℕ) : Set (ℕ × Bool) :=
  ⋃ n : ℕ, (upStep cnf)^[n] ∅

/-- `upLfp cnf` is closed under `upStep cnf`. -/
theorem upStep_upLfp_subset (cnf : CNF ℕ) : upStep cnf (upLfp cnf) ⊆ upLfp cnf := by
  intro l hl
  rcases hl with ⟨l₀, l₁, l₂, hmem, hcase⟩
  have hLift : ∀ (a b : Literal ℕ),
      (a = l ∨ flipLit a ∈ upLfp cnf) → (b = l ∨ flipLit b ∈ upLfp cnf) →
      ∃ N, (a = l ∨ flipLit a ∈ (upStep cnf)^[N] ∅) ∧
        (b = l ∨ flipLit b ∈ (upStep cnf)^[N] ∅) := by
    intro a b ha hb
    have hiter_mono : ∀ {m n}, m ≤ n → (upStep cnf)^[m] ∅ ⊆ (upStep cnf)^[n] ∅ := by
      intro m n hmn
      induction n with
      | zero =>
        obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
        exact subset_rfl
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
        · exact subset_rfl
        · refine (ih (Nat.le_of_lt_succ hlt)).trans ?_
          clear hmn hlt ih
          induction n with
          | zero => simp
          | succ n ih2 =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact upStep_mono cnf ih2
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
      · rcases Set.mem_iUnion.mp hb' with ⟨n, hn⟩
        exact ⟨n, Or.inl rfl, Or.inr hn⟩
    · rcases Set.mem_iUnion.mp ha' with ⟨n₁, hn₁⟩
      rcases hb with rfl | hb'
      · exact ⟨n₁, Or.inr hn₁, Or.inl rfl⟩
      · rcases Set.mem_iUnion.mp hb' with ⟨n₂, hn₂⟩
        exact ⟨max n₁ n₂, Or.inr (hiter_mono (le_max_left _ _) hn₁),
          Or.inr (hiter_mono (le_max_right _ _) hn₂)⟩
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · obtain ⟨N, h1', h2'⟩ := hLift l₁ l₂ h1 h2
    exact Set.mem_iUnion.mpr ⟨N + 1, by
      rw [Function.iterate_succ_apply']
      exact ⟨l₀, l₁, l₂, hmem, Or.inl ⟨h0, h1', h2'⟩⟩⟩
  · obtain ⟨N, h1', h2'⟩ := hLift l₀ l₂ h1 h2
    exact Set.mem_iUnion.mpr ⟨N + 1, by
      rw [Function.iterate_succ_apply']
      exact ⟨l₀, l₁, l₂, hmem, Or.inr (Or.inl ⟨h0, h1', h2'⟩)⟩⟩
  · obtain ⟨N, h1', h2'⟩ := hLift l₀ l₁ h1 h2
    exact Set.mem_iUnion.mpr ⟨N + 1, by
      rw [Function.iterate_succ_apply']
      exact ⟨l₀, l₁, l₂, hmem, Or.inr (Or.inr ⟨h0, h1', h2'⟩)⟩⟩

/-- Soundness of unit propagation: every satisfying assignment `σ` contains `upLfp cnf`. -/
theorem upLfp_subset_of_eval_eq_true {cnf : CNF ℕ} {σ : ℕ → Bool}
    (hσ : cnf.eval σ = true) :
    ∀ l ∈ upLfp cnf, σ l.1 = l.2 := by
  have hstep : ∀ n l, l ∈ (upStep cnf)^[n] ∅ → σ l.1 = l.2 := by
    intro n
    induction n with
    | zero => intro l hl; cases hl
    | succ n ih =>
      intro l hl
      rw [Function.iterate_succ_apply'] at hl
      rcases hl with ⟨l₀, l₁, l₂, hmem, hcase⟩
      have hcl : Clause.eval σ [l₀, l₁, l₂] = true := by
        rw [CNF.eval_eq_true_iff] at hσ
        exact hσ [l₀, l₁, l₂] hmem
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
        Literal.eval] at hcl
      have hcheck : ∀ a b : Literal ℕ,
          (a = l ∨ flipLit a ∈ (upStep cnf)^[n] ∅) →
          (b = l ∨ flipLit b ∈ (upStep cnf)^[n] ∅) →
          (decide (σ l.1 = l.2) = true ∨ decide (σ a.1 = a.2) = true ∨
            decide (σ b.1 = b.2) = true) →
          σ l.1 = l.2 := by
        intro a b ha hb hdisj
        rcases hdisj with hl' | ha' | hb'
        · exact of_decide_eq_true hl'
        · rcases ha with rfl | hfa
          · exact of_decide_eq_true ha'
          · have h1 := ih _ hfa
            have h2 := of_decide_eq_true ha'
            simp only [flipLit] at h1
            rw [h2] at h1; cases a.2 <;> simp at h1
        · rcases hb with rfl | hfb
          · exact of_decide_eq_true hb'
          · have h1 := ih _ hfb
            have h2 := of_decide_eq_true hb'
            simp only [flipLit] at h1
            rw [h2] at h1; cases b.2 <;> simp at h1
      rcases hcase with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact hcheck l₁ l₂ h1 h2 (by tauto)
      · exact hcheck l₀ l₂ h1 h2 (by tauto)
      · exact hcheck l₀ l₁ h1 h2 (by tauto)
  intro l hl
  rcases Set.mem_iUnion.mp hl with ⟨n, hn⟩
  exact hstep n l hn

/-- Unit propagation derives a unit clause `[l, l, l]`. -/
private theorem mem_upLfp_of_unit {cnf : CNF ℕ} {l : Literal ℕ}
    (h : [l, l, l] ∈ cnf) : l ∈ upLfp cnf :=
  upStep_upLfp_subset cnf ⟨l, l, l, h, Or.inl ⟨rfl, Or.inl rfl, Or.inl rfl⟩⟩

/-- Unit propagation derives `w` from a 2-clause `[w, a, a]` once `flipLit a ∈ upLfp`. -/
private theorem mem_upLfp_of_two {cnf : CNF ℕ} {w a : Literal ℕ}
    (h : [w, a, a] ∈ cnf) (ha : flipLit a ∈ upLfp cnf) : w ∈ upLfp cnf :=
  upStep_upLfp_subset cnf ⟨w, a, a, h, Or.inl ⟨rfl, Or.inr ha, Or.inr ha⟩⟩

/-- Unit propagation derives `w` from `[w, a, b]` once `flipLit a, flipLit b ∈ upLfp`. -/
private theorem mem_upLfp_of_three {cnf : CNF ℕ} {w a b : Literal ℕ}
    (h : [w, a, b] ∈ cnf) (ha : flipLit a ∈ upLfp cnf) (hb : flipLit b ∈ upLfp cnf) :
    w ∈ upLfp cnf :=
  upStep_upLfp_subset cnf ⟨w, a, b, h, Or.inl ⟨rfl, Or.inr ha, Or.inr hb⟩⟩

/-- Unit propagation derives the gate output literal from its three Tseitin clauses. -/
private theorem mem_upLfp_of_tseitin {cnf : CNF ℕ} {op : Op} {w a b : ℕ} {va vb : Bool}
    (hcls : ∀ j : Fin 3, tseitinClause op w a b j ∈ cnf)
    (ha : (a, va) ∈ upLfp cnf) (hb : (b, vb) ∈ upLfp cnf) :
    (w, op.value va vb) ∈ upLfp cnf := by
  cases op with
  | const v =>
    exact mem_upLfp_of_unit (hcls 0)
  | not =>
    cases va
    · exact mem_upLfp_of_two (hcls 0) (by simpa [flipLit] using ha)
    · exact mem_upLfp_of_two (hcls 1) (by simpa [flipLit] using ha)
  | and =>
    cases va with
    | false => exact mem_upLfp_of_two (hcls 0) (by simpa [flipLit] using ha)
    | true =>
      cases vb with
      | false => exact mem_upLfp_of_two (hcls 1) (by simpa [flipLit] using hb)
      | true =>
        exact mem_upLfp_of_three (hcls 2) (by simpa [flipLit] using ha)
          (by simpa [flipLit] using hb)
  | or =>
    cases va with
    | true => exact mem_upLfp_of_two (hcls 0) (by simpa [flipLit] using ha)
    | false =>
      cases vb with
      | true => exact mem_upLfp_of_two (hcls 1) (by simpa [flipLit] using hb)
      | false =>
        exact mem_upLfp_of_three (hcls 2) (by simpa [flipLit] using ha)
          (by simpa [flipLit] using hb)

private theorem pack_fields_lt {s c d a b t : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ c)
    (ht : t < 2 ^ d) : a + 2 ^ s * (b + 2 ^ c * t) < 2 ^ (s + c + d) := by
  have h1 : b + 2 ^ c * t < 2 ^ c * 2 ^ d := by
    have : 2 ^ c * (t + 1) ≤ 2 ^ c * 2 ^ d := Nat.mul_le_mul_left _ ht
    nlinarith
  have h2 : 2 ^ s * (b + 2 ^ c * t + 1) ≤ 2 ^ s * (2 ^ c * 2 ^ d) :=
    Nat.mul_le_mul_left _ h1
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  nlinarith

/-- **Soundness and completeness of 3-CNF unit propagation on `Tableau.succinctCNF`** (with all
inputs fixed, `n = x.length < 2 * T`): `succinctCNF tm x x.length T` is satisfiable iff `upLfp`
contains no contradictory literal pair `(v, true)` and `(v, false)` with `v < 2 ^ labelBits`. -/
theorem satisfiable_succinctCNF_iff_upLfp_consistent
    {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {x : List Bool} {T : ℕ} (hn : x.length < 2 * T) :
    (Tableau.succinctCNF tm x x.length T).Satisfiable ↔
      ¬∃ v < 2 ^ Tableau.labelBits k State T,
        (v, true) ∈ upLfp (Tableau.succinctCNF tm x x.length T) ∧
        (v, false) ∈ upLfp (Tableau.succinctCNF tm x x.length T) := by
  set cnf := Tableau.succinctCNF tm x x.length T
  constructor
  · rintro ⟨σ, hσ⟩ ⟨v, _, ht, hf⟩
    have h1 := upLfp_subset_of_eval_eq_true hσ (v, true) ht
    have h2 := upLfp_subset_of_eval_eq_true hσ (v, false) hf
    rw [h1] at h2
    cases h2
  · intro hcons
    -- Helper: every valid `(j, tag, p)` clause belongs to `cnf`.
    have hcb : 2 * T < 2 ^ Tableau.colBits T := Nat.lt_size_self _
    have hpay {p : ℕ} (hp : p < 2 ^ Tableau.colBits T) :
        p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
      hp.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmem_field : ∀ {j tag p : ℕ}, j < 4 → tag < 4 →
        p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) →
        Tableau.clauseOf tm x x.length T j tag p ∈ cnf := by
      intro j tag p hj htag hp
      rw [← Tableau.clauseAt_fields tm x x.length T p hj htag]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Tableau.fields_lt_clauseBits hj htag hp), rfl⟩
    -- Deterministic wire valuation of the tableau circuit on input `x`.
    let vals := evalCode interpretation false x (Tableau.gates tm x.length T)
    let τ : ℕ → Bool := fun w ↦ vals.getD w false
    have hcode := Tableau.isCodeFrom_gates tm x.length T
    have hgates_len : (Tableau.gates tm x.length T).length = Tableau.numGates k State T := by
      simp [Tableau.gates]
    -- Strong induction: every wire `w < x.length + numGates` has `(wireLabel w, τ w) ∈ upLfp cnf`.
    have hwire_in : ∀ w < x.length + Tableau.numGates k State T,
        (Tableau.wireLabel k State x.length T w, τ w) ∈ upLfp cnf := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw
        by_cases hwx : w < x.length
        · have hτw : τ w = x[w] := by
            dsimp only [τ, vals]
            rw [getD_evalCode_of_lt _ _ _ _ hwx]
            simp [List.getD_eq_getElem?_getD, hwx]
          rw [hτw, Tableau.wireLabel_of_lt hwx]
          have hc := hmem_field (j := 0) (tag := 1) (p := w) (by omega) (by omega)
            (hpay (by omega))
          simp only [Tableau.clauseOf, show 0 < 3 by omega, ↓reduceDIte,
            show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hwx, and_self] at hc
          exact mem_upLfp_of_unit hc
        · set g := w - x.length
          have hg : g < Tableau.numGates k State T := by omega
          have hw_eq : w = x.length + g := by omega
          have hgate_eq : (Tableau.gates tm x.length T)[g]? =
              some (Tableau.gateCode tm x.length T g) := by
            rw [List.getElem?_eq_getElem (by rw [hgates_len]; exact hg)]
            simp [Tableau.gates]
          have hτg : τ w = (Tableau.gateCode tm x.length T g).1.value
              (τ ((Tableau.gateCode tm x.length T g).2.getD 0 0))
              (τ ((Tableau.gateCode tm x.length T g).2.getD 1 0)) := by
            have heval := getD_evalCode interpretation false x hcode hgate_eq
            have harity := (hcode.getElem g (by rw [hgates_len]; exact hg)).1
            have hge : (Tableau.gates tm x.length T)[g]'(by rw [hgates_len]; exact hg) =
                Tableau.gateCode tm x.length T g := by simp [Tableau.gates]
            rw [hge] at harity
            rw [hw_eq]
            dsimp only [τ]
            rw [heval, interpretation_eq_value _ harity]
          by_cases hg2 : g < 2
          · have hgc : Tableau.gateCode tm x.length T g = (.const (decide (g = 1)), []) := by
              simp [Tableau.gateCode, hg2]
            have hτc : τ w = decide (g = 1) := by rw [hτg, hgc]; rfl
            have hw' : w = x.length + (decide (g = 1)).toNat := by
              rcases (show g = 0 ∨ g = 1 by omega) with hg0 | hg1
              · simp [hg0, hw_eq]
              · simp [hg1, hw_eq]
            rw [hτc, hw', Tableau.wireLabel_const]
            have hc := hmem_field (j := 0) (tag := 0) (p := g) (by omega) (by omega)
              (hpay (by omega))
            simp only [Tableau.clauseOf, show 0 < 3 by omega, ↓reduceDIte, ↓reduceIte, hg2] at hc
            exact mem_upLfp_of_unit hc
          · obtain ⟨t, ht, l, c, hl, hweq⟩ := Tableau.exists_wire_eq
              (k := k) (State := State) (n := x.length) (Nat.le_of_not_lt hg2) hg
            have hwn : w = Tableau.wire x.length T t l c := by
              have : x.length + (Tableau.wire x.length T t l c - x.length) =
                  Tableau.wire x.length T t l c := by simp only [Tableau.wire]; omega
              omega
            have hp := pack_fields_lt (Tableau.slot_lt_two_pow l)
              (lt_of_lt_of_le hl.lt (Tableau.numCols_le_two_pow T))
              (Tableau.lt_two_pow_timeBits ht)
            have hpos_mem : ∀ j : Fin 3, Tableau.posClause tm x.length T t c l j ∈ cnf := by
              intro j
              rw [← Tableau.clauseOf_pos tm x j ht hl]
              exact hmem_field (by omega) (by omega) hp
            have hgc_wire : Tableau.gateCode tm x.length T g =
                Tableau.gateAt tm x.length T t c l := by
              rw [← hweq, Tableau.gateCode_wire tm hl]
            by_cases ht0 : t = 0
            · subst ht0
              have hτ0 : τ w = Tableau.initBit tm T c l := by
                rw [hτg, hgc_wire]; simp [Tableau.gateAt, Op.value]
              rw [hτ0, hwn, Tableau.wireLabel_wire hl]
              have hc := hpos_mem 0
              simp only [Tableau.posClause, ↓reduceIte] at hc
              exact mem_upLfp_of_unit hc
            · have hwin := Tableau.table_inWindow (n := x.length) hl.lt tm l
              rcases htab : Tableau.table tm l with ⟨op, left, right⟩
              simp only [htab] at hwin
              have hτ_op : τ w = op.value (τ (left.resolve x.length T t c))
                  (τ (right.resolve x.length T t c)) := by
                rw [hτg, hgc_wire]
                simp only [Tableau.gateAt, ht0, ↓reduceIte, htab]
                cases op <;> rfl
              have hargs_lt := (hcode.getElem g (by rw [hgates_len]; exact hg)).2
              have hge : (Tableau.gates tm x.length T)[g]'(by rw [hgates_len]; exact hg) =
                  Tableau.gateAt tm x.length T t c l := by
                rw [← hgc_wire]; simp [Tableau.gates]
              rw [hge] at hargs_lt
              have hcls : ∀ j : Fin 3,
                  tseitinClause op (Tableau.posLabel k State T t c l)
                    (left.label x.length T t c) (right.label x.length T t c) j ∈ cnf := by
                intro j
                have hc := hpos_mem j
                simp only [Tableau.posClause, ht0, ↓reduceIte, htab] at hc
                exact hc
              rw [hτ_op, hwn, Tableau.wireLabel_wire hl]
              cases op with
              | const v => exact mem_upLfp_of_unit (hcls 0)
              | not =>
                have hleft_lt : left.resolve x.length T t c < w := by
                  have := hargs_lt (left.resolve x.length T t c) (by
                    simp [Tableau.gateAt, Tableau.argsOf, ht0, htab])
                  omega
                have ha := ih _ hleft_lt (by omega)
                rw [Tableau.wireLabel_resolve hwin.1] at ha
                cases htv : τ (left.resolve x.length T t c)
                · exact mem_upLfp_of_two (hcls 0) (by simpa [flipLit, htv] using ha)
                · exact mem_upLfp_of_two (hcls 1) (by simpa [flipLit, htv] using ha)
              | and =>
                have hleft_lt : left.resolve x.length T t c < w := by
                  have := hargs_lt (left.resolve x.length T t c) (by
                    simp [Tableau.gateAt, Tableau.argsOf, ht0, htab])
                  omega
                have hright_lt : right.resolve x.length T t c < w := by
                  have := hargs_lt (right.resolve x.length T t c) (by
                    simp [Tableau.gateAt, Tableau.argsOf, ht0, htab])
                  omega
                have ha := ih _ hleft_lt (by omega)
                have hb := ih _ hright_lt (by omega)
                rw [Tableau.wireLabel_resolve hwin.1] at ha
                rw [Tableau.wireLabel_resolve hwin.2] at hb
                exact mem_upLfp_of_tseitin hcls ha hb
              | or =>
                have hleft_lt : left.resolve x.length T t c < w := by
                  have := hargs_lt (left.resolve x.length T t c) (by
                    simp [Tableau.gateAt, Tableau.argsOf, ht0, htab])
                  omega
                have hright_lt : right.resolve x.length T t c < w := by
                  have := hargs_lt (right.resolve x.length T t c) (by
                    simp [Tableau.gateAt, Tableau.argsOf, ht0, htab])
                  omega
                have ha := ih _ hleft_lt (by omega)
                have hb := ih _ hright_lt (by omega)
                rw [Tableau.wireLabel_resolve hwin.1] at ha
                rw [Tableau.wireLabel_resolve hwin.2] at hb
                exact mem_upLfp_of_tseitin hcls ha hb
    -- Output wire has `(outLabel, τ outWire) ∈ upLfp` and unit clause gives `(outLabel, true)`.
    have hout_lt := Tableau.outWire_lt (k := k) (State := State) x.length T
    have hout_in := hwire_in (Tableau.outWire k State x.length T) hout_lt
    have hout_ok : (Tableau.Loc.gf (k := k) (State := State) (.out (.one true)) true 7).ColOK T 0 :=
      rfl
    have hout_lbl : Tableau.wireLabel k State x.length T (Tableau.outWire k State x.length T) =
        Tableau.outLabel k State T := by
      simp [Tableau.outWire, Tableau.wireLabel_wire hout_ok, Tableau.outLabel]
    rw [hout_lbl] at hout_in
    have hout_unit : (Tableau.outLabel k State T, true) ∈ upLfp cnf := by
      have hc := hmem_field (j := 0) (tag := 3) (p := 0) (by omega) (by omega) (Nat.two_pow_pos _)
      simp only [Tableau.clauseOf, show 0 < 3 by omega, ↓reduceDIte,
        show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
        ↓reduceIte, and_self] at hc
      exact mem_upLfp_of_unit hc
    have hout_bound : Tableau.outLabel k State T < 2 ^ Tableau.labelBits k State T := by
      let outLoc := Tableau.Loc.gf (k := k) (State := State) (.out (.one true)) true 7
      have hp := pack_fields_lt
        (Tableau.slot_lt_two_pow outLoc)
        (Nat.two_pow_pos (Tableau.colBits T))
        (Tableau.lt_two_pow_timeBits (le_refl T))
      have h4 : 4 * (outLoc.slot +
          2 ^ Tableau.slotBits k State * (0 + 2 ^ Tableau.colBits T * T) + 1) ≤
          4 * 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
        Nat.mul_le_mul_left 4 hp
      simp only [Tableau.outLabel, Tableau.posLabel, Tableau.labelBits]
      rw [Nat.pow_add]
      dsimp only [outLoc] at h4
      omega
    -- Therefore `τ outWire = true`, so `tseitinSatCNF` (hence `succinctCNF`) is satisfiable.
    have hτ_out : τ (Tableau.outWire k State x.length T) = true := by
      cases hval : τ (Tableau.outWire k State x.length T) with
      | true => rfl
      | false =>
        rw [hval] at hout_in
        exact absurd ⟨Tableau.outLabel k State T, hout_bound, hout_unit, hout_in⟩ hcons
    rw [Tableau.satisfiable_succinctCNF_iff_tseitin tm hn le_rfl]
    refine ⟨τ, (eval_tseitinSatCNF_eq_true_iff _ _ _ _ _).mpr ⟨hτ_out, fun i hi ↦ ?_, ?_⟩⟩
    · dsimp only [τ, vals]
      rw [getD_evalCode_of_lt _ _ _ _ hi]
      simp [List.getD_eq_getElem?_getD, hi]
    · rw [eval_tseitinCNF_eq_true_iff]
      intro g hg
      have hgate_eq : (Tableau.gates tm x.length T)[g]? =
          some ((Tableau.gates tm x.length T)[g]'hg) := List.getElem?_eq_getElem hg
      have heval := getD_evalCode interpretation false x hcode hgate_eq
      have harity := (hcode.getElem g hg).1
      dsimp only [τ]
      rw [heval, interpretation_eq_value _ harity]

end Papers.arxiv_2601_12361
