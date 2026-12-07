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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Recognition of Acyclic and Tree-Shaped Kripke Structures

This module defines polynomial-time Boolean recognizers for `WellFormed`, `IsAcyclic`, and
`IsTreeShaped` Kripke structures (Section 2 of `arXiv:2601.12361`) and proves their soundness,
completeness, and `ComputableInPolyTime` certificates.

## Main definitions

* `isWellFormedBool`, `isAcyclicBool`, `isTreeShapedBool`: decidable recognizers.

## Main results

* `isWellFormedBool_eq_true_iff`, `computableInPolyTime_isWellFormedBool`.
* `isAcyclicBool_eq_true_iff`, `computableInPolyTime_isAcyclicBool`.
* `isTreeShapedBool_eq_true_iff`, `computableInPolyTime_isTreeShapedBool`.
-/

public section

namespace Papers.arxiv_2601_12361

open Turing.MultiTapeTM

/-! ### Polynomial-Time Recognition of Acyclicity and Tree-Shapedness -/

/-- Initial strict-edge adjacency matrix of `K` flattened into a `List Bool` of length
`K.numStates * K.numStates`. -/
@[expose]
def strictAdjMat (K : KripkeStructure) : List Bool :=
  (List.range K.numStates).flatMap fun u ↦
    (List.range K.numStates).map fun v ↦
      K.edges.contains (u, v) && decide (u ≠ v)

/-- One Warshall/matrix-squaring closure step on a flattened `n × n` Boolean reachability
matrix. -/
@[expose]
def reachMatStep (n : ℕ) (mat : List Bool) : List Bool :=
  (List.range n).flatMap fun u ↦
    (List.range n).map fun v ↦
      mat.getD (u * n + v) false ||
      (List.range n).any fun w ↦
        mat.getD (u * n + w) false && mat.getD (w * n + v) false

/-- Transitive closure of strict edges computed by `K.numStates` steps of `reachMatStep`. -/
@[expose]
def strictReachMat (K : KripkeStructure) : List Bool :=
  (reachMatStep K.numStates)^[K.numStates] (strictAdjMat K)

private theorem length_strictAdjMat (K : KripkeStructure) :
    (strictAdjMat K).length = K.numStates * K.numStates := by
  simp [strictAdjMat, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem length_reachMatStep (n : ℕ) (mat : List Bool) :
    (reachMatStep n mat).length = n * n := by
  simp [reachMatStep, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getElem?_flatMap_const_len {α β : Type*} {l : List α} {g : α → List β} {k : ℕ}
    (hlen : ∀ a ∈ l, (g a).length = k) :
    ∀ {u v : ℕ} (hu : u < l.length), v < k →
      (l.flatMap g)[u * k + v]? = (g (l[u]'hu))[v]? := by
  induction l with
  | nil => intro u _ hu; cases hu
  | cons a as ih =>
    intro u v hu hv
    simp only [List.flatMap_cons]
    have ha_len : (g a).length = k := hlen a (List.mem_cons_self ..)
    cases u with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ u =>
      have hge : (g a).length ≤ (u + 1) * k + v := by
        rw [ha_len, Nat.succ_mul]
        omega
      rw [List.getElem?_append_right hge]
      have hsub : (u + 1) * k + v - (g a).length = u * k + v := by
        rw [ha_len, Nat.succ_mul]
        omega
      rw [hsub]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_succ_lt_succ hu) hv

private theorem getD_flatMap_range {n : ℕ} {f : ℕ → ℕ → Bool} {u v : ℕ} (hu : u < n) (hv : v < n) :
    ((List.range n).flatMap fun i ↦ (List.range n).map (f i)).getD (u * n + v) false = f u v := by
  have hlen_inner : ∀ i ∈ List.range n, ((List.range n).map (f i)).length = n := fun _ _ ↦ by simp
  have hget := getElem?_flatMap_const_len hlen_inner (u := u) (v := v) (by simpa using hu) hv
  rw [List.getD_eq_getElem?_getD, hget]
  simp [List.getElem?_range hv]

private theorem strictReach_step_iff (K : KripkeStructure) (hK : K.WellFormed) :
    ∀ k u v, u < K.numStates → v < K.numStates →
      (((reachMatStep K.numStates)^[k] (strictAdjMat K)).getD (u * K.numStates + v) false = true ↔
        ∃ m, 1 ≤ m ∧ m ≤ 2 ^ k ∧ K.StrictWalk m u v) := by
  intro k
  induction k with
  | zero =>
    intro u v hu hv
    simp only [Function.iterate_zero, id_eq, strictAdjMat, getD_flatMap_range hu hv,
      Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, Nat.pow_zero]
    constructor
    · intro h
      exact ⟨1, le_rfl, le_rfl, u, rfl, h⟩
    · rintro ⟨m, hm1, hm2, hrel⟩
      have hm : m = 1 := by omega
      subst hm
      rcases hrel with ⟨w, rfl, hwv⟩
      exact hwv
  | succ k ih =>
    intro u v hu hv
    rw [Function.iterate_succ_apply']
    simp only [reachMatStep, getD_flatMap_range hu hv, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (h1 | ⟨w, hw, h1, h2⟩)
      · obtain ⟨m, hm1, hm2, hrel⟩ := (ih u v hu hv).mp h1
        exact ⟨m, hm1, hm2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)), hrel⟩
      · obtain ⟨m₁, hm₁1, hm₁2, hr₁⟩ := (ih u w hu hw).mp h1
        obtain ⟨m₂, hm₂1, hm₂2, hr₂⟩ := (ih w v hw hv).mp h2
        refine ⟨m₁ + m₂, by omega, ?_, (KripkeStructure.StrictWalk.add K).mpr ⟨w, hr₁, hr₂⟩⟩
        rw [Nat.pow_succ, Nat.mul_two]
        omega
    · rintro ⟨m, hm1, hm2, hrel⟩
      by_cases hle : m ≤ 2 ^ k
      · left
        exact (ih u v hu hv).mpr ⟨m, hm1, hle, hrel⟩
      · right
        have hsplit : m = 2 ^ k + (m - 2 ^ k) := by omega
        rw [hsplit, KripkeStructure.StrictWalk.add] at hrel
        obtain ⟨w, hr₁, hr₂⟩ := hrel
        have hw : w < K.numStates := by
          have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hsub : 2 ^ k = (2 ^ k - 1) + 1 := by omega
          rw [hsub] at hr₁
          rcases hr₁ with ⟨w', _, hlast⟩
          exact (hK.2.1 _ hlast.1).2
        refine ⟨w, hw, ?_, ?_⟩
        · exact (ih u w hu hw).mpr ⟨2 ^ k, Nat.one_le_two_pow, le_rfl, hr₁⟩
        · exact (ih w v hw hv).mpr ⟨m - 2 ^ k, by omega, by
            rw [Nat.pow_succ, Nat.mul_two] at hm2; omega, hr₂⟩

private theorem transGen_iff_exists_strictWalk_le (K : KripkeStructure) (hK : K.WellFormed)
    {u v : ℕ} (hu : u < K.numStates) :
    Relation.TransGen K.StrictEdge u v ↔
      ∃ m, 1 ≤ m ∧ m ≤ K.numStates ∧ K.StrictWalk m u v := by
  constructor
  · intro h
    obtain ⟨m, hm1, hrel⟩ := (K.transGen_strictEdge_iff_exists_strictWalk).mp h
    classical
    let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧ K.StrictWalk k u v
    have hP : ∃ k, P k := ⟨m, hm1, hrel⟩
    let m₀ := Nat.find hP
    have hm₀ : P m₀ := Nat.find_spec hP
    refine ⟨m₀, hm₀.1, ?_, hm₀.2⟩
    by_contra hbig
    obtain ⟨f, hf0, hfm, hfstep⟩ := hm₀.2.exists_fun
    have hflt : ∀ i ≤ m₀, f i < K.numStates := by
      intro i hi
      cases i with
      | zero => rwa [hf0]
      | succ i => exact (hK.2.1 _ (hfstep i (by omega)).1).2
    have hlt_card : (Finset.range K.numStates).card < (Finset.range m₀).card := by
      simp only [Finset.card_range]
      omega
    have hmaps : ∀ i ∈ Finset.range m₀, f i ∈ Finset.range K.numStates := fun i hi ↦
      Finset.mem_range.mpr (hflt i (by simp only [Finset.mem_range] at hi; omega))
    obtain ⟨a, ha, b, hb, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
    simp only [Finset.mem_range] at ha hb
    have hcomp : ∀ s t, s ≤ t → t ≤ m₀ → K.StrictWalk (t - s) (f s) (f t) := by
      intro s t hst htm
      have : ∀ d, s + d ≤ m₀ → K.StrictWalk d (f s) (f (s + d)) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ihd =>
          intro hsd
          exact ⟨f (s + d), ihd (by omega), hfstep (s + d) (by omega)⟩
      have h' := this (t - s) (by omega)
      rwa [Nat.add_sub_cancel' hst] at h'
    have hshort_pair : ∀ x y, x < y → y < m₀ → f x = f y → False := by
      intro x y hxy hym hfxy
      have h1 := hcomp 0 x (Nat.zero_le x) (by omega)
      have h2 := hcomp y m₀ (by omega) le_rfl
      rw [hf0, Nat.sub_zero] at h1
      rw [hfm, ← hfxy] at h2
      have hshort : K.StrictWalk (x + (m₀ - y)) u v :=
        (KripkeStructure.StrictWalk.add K).mpr ⟨f x, h1, h2⟩
      exact Nat.find_min hP (by omega) ⟨by omega, hshort⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hshort_pair a b hlt hb hab
    · exact hshort_pair b a hgt ha hab.symm
  · rintro ⟨m, hm1, _, hrel⟩
    exact (K.transGen_strictEdge_iff_exists_strictWalk).mpr ⟨m, hm1, hrel⟩

/-- Polynomial-time Boolean recognizer for `K.WellFormed`. -/
@[expose]
def isWellFormedBool (K : KripkeStructure) : Bool :=
  decide (K.init < K.numStates) &&
  K.edges.all (fun e ↦ decide (e.1 < K.numStates) && decide (e.2 < K.numStates)) &&
  (List.range K.numStates).all fun s ↦ K.edges.any fun e ↦ decide (e.1 = s)

theorem isWellFormedBool_eq_true_iff (K : KripkeStructure) :
    isWellFormedBool K = true ↔ K.WellFormed := by
  simp only [isWellFormedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, KripkeStructure.wellFormed_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s hs ↦ ?_⟩
    obtain ⟨⟨a, b⟩, hab, ha⟩ := h3 s hs
    dsimp only at ha
    subst ha
    exact ⟨b, hab⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s hs ↦ ?_⟩
    obtain ⟨s', hs'⟩ := h3 s hs
    exact ⟨(s, s'), hs', rfl⟩

/-- Polynomial-time Boolean recognizer for `K.IsAcyclic`. -/
@[expose]
def isAcyclicBool (K : KripkeStructure) : Bool :=
  isWellFormedBool K &&
  (List.range K.numStates).all (fun s ↦
    !((strictReachMat K).getD (s * K.numStates + s) false)) &&
  (List.range K.numStates).all fun s ↦
    !(K.edges.contains (s, s)) || K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s)

theorem isAcyclicBool_eq_true_iff (K : KripkeStructure) :
    isAcyclicBool K = true ↔ K.IsAcyclic := by
  rw [KripkeStructure.isAcyclic_iff]
  unfold isAcyclicBool
  simp only [Bool.and_eq_true, isWellFormedBool_eq_true_iff, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hWF, hnoDiag⟩, hloop⟩
    refine ⟨hWF, fun s hs ↦ ?_, fun s hss s' hss' ↦ ?_⟩
    · have hs_lt : s < K.numStates := by
        rcases Relation.TransGen.head'_iff.mp hs with ⟨w, hw, _⟩
        exact (hWF.2.1 _ hw.1).1
      obtain ⟨m, hm1, hmle, hrel⟩ := (transGen_iff_exists_strictWalk_le K hWF hs_lt).mp hs
      have hpow : K.numStates ≤ 2 ^ K.numStates := Nat.le_of_lt Nat.lt_two_pow_self
      have htrue := (strictReach_step_iff K hWF K.numStates s s hs_lt hs_lt).mpr
        ⟨m, hm1, hmle.trans hpow, hrel⟩
      have hfalse := hnoDiag s hs_lt
      rw [strictReachMat] at hfalse
      rw [htrue] at hfalse
      cases hfalse
    · have hs_lt : s < K.numStates := (hWF.2.1 _ hss).1
      rcases hloop s hs_lt with hnot | hall
      · have htrue : K.edges.contains (s, s) = true := List.contains_iff_mem.mpr hss
        rw [htrue] at hnot
        cases hnot
      · rcases hall (s, s') hss' with hne | heq
        · exact (hne rfl).elim
        · exact heq
  · rintro ⟨hWF, hnoCyc, hloop⟩
    refine ⟨⟨hWF, fun s hs ↦ ?_⟩, fun s _ ↦ ?_⟩
    · by_contra hne
      have htrue : (strictReachMat K).getD (s * K.numStates + s) false = true := by
        cases h : (strictReachMat K).getD (s * K.numStates + s) false
        · exact (hne h).elim
        · rfl
      obtain ⟨m, hm1, _, hrel⟩ := (strictReach_step_iff K hWF K.numStates s s hs hs).mp htrue
      exact hnoCyc s ((K.transGen_strictEdge_iff_exists_strictWalk).mpr ⟨m, hm1, hrel⟩)
    · by_cases hss : (s, s) ∈ K.edges
      · right
        intro e he
        by_cases he1 : e.1 = s
        · right
          exact hloop s hss e.2 (by rwa [← he1])
        · left; exact he1
      · left
        exact Bool.eq_false_iff.mpr fun h ↦ hss (List.contains_iff_mem.mp h)

/-- Polynomial-time Boolean recognizer for `K.IsTreeShaped`. -/
@[expose]
def isTreeShapedBool (K : KripkeStructure) : Bool :=
  isAcyclicBool K &&
  (List.range K.numStates).all (fun s' ↦
    decide (s' = K.init) ||
    decide (((List.range K.numStates).countP fun s ↦
      decide (s ≠ s') && K.edges.contains (s, s')) = 1)) &&
  K.edges.all (fun e ↦ decide (e.2 ≠ K.init) || decide (e.1 = K.init)) &&
  (List.range K.numStates).all fun s ↦
    K.edges.contains (s, s) == K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s)

theorem isTreeShapedBool_eq_true_iff (K : KripkeStructure) :
    isTreeShapedBool K = true ↔ K.IsTreeShaped := by
  rw [KripkeStructure.isTreeShaped_iff]
  unfold isTreeShapedBool
  simp only [Bool.and_eq_true, isAcyclicBool_eq_true_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hAc, hpred⟩, hnoIn⟩, hleaf⟩
    refine ⟨hAc, fun s' hs' hne ↦ ?_, fun s hs hin ↦ ?_, fun s hs ↦ ?_⟩
    · rcases hpred s' hs' with heq | hcnt
      · exact (hne heq).elim
      · have hpos : 0 < (List.range K.numStates).countP
            (fun s ↦ decide (s ≠ s') && K.edges.contains (s, s')) := by omega
        rw [List.countP_pos_iff] at hpos
        obtain ⟨s, hs_mem, hs_ok⟩ := hpos
        simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_eq_mem] at hs_mem hs_ok
        refine ⟨s, hs_ok, fun t ht ↦ ?_⟩
        by_contra htne
        have ht_lt : t < K.numStates := (hAc.1.2.1 _ ht.2).1
        have h2 : 2 ≤ (List.range K.numStates).countP
            (fun x ↦ decide (x ≠ s') && K.edges.contains (x, s')) := by
          let p := fun x ↦ decide (x ≠ s') && K.edges.contains (x, s')
          have hp_s : p s = true := by simp [p, hs_ok]
          have hp_t : p t = true := by simp [p, ht]
          have hnodup : (List.range K.numStates).Nodup := List.nodup_range
          have hsub : ({s, t} : Finset ℕ) ⊆
              ((List.range K.numStates).filter p).toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              simp [List.mem_toFinset, hs_mem, ht_lt, hp_s, hp_t]
          have hcard2 : ({s, t} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm htne)
          have hle := Finset.card_le_card hsub
          rw [hcard2, List.toFinset_card_of_nodup (hnodup.filter _),
            ← List.countP_eq_length_filter] at hle
          exact hle
        omega
    · rcases hnoIn (s, K.init) hin with hne | heq
      · exact hne rfl
      · exact hs heq
    · have h := hleaf s hs
      constructor
      · intro hss s' hs'
        have hall : (K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s)) = true := by
          rw [← h]; exact List.contains_iff_mem.mpr hss
        rw [List.all_eq_true] at hall
        rcases Bool.or_eq_true_iff.mp (hall (s, s') hs') with hne | heq
        · exact ((of_decide_eq_true hne) rfl).elim
        · exact of_decide_eq_true heq
      · intro hall
        have htrue : (K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s)) = true := by
          rw [List.all_eq_true]
          intro e he
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          by_cases he1 : e.1 = s
          · right; exact hall e.2 (by rwa [← he1])
          · left; exact he1
        have := h.trans htrue
        exact List.contains_iff_mem.mp this
  · rintro ⟨hAc, hpred, hnoIn, hleaf⟩
    refine ⟨⟨⟨hAc, fun s' hs' ↦ ?_⟩, fun e he ↦ ?_⟩, fun s hs ↦ ?_⟩
    · by_cases hinit : s' = K.init
      · left; exact hinit
      · right
        obtain ⟨s, hs_ok, huniq⟩ := hpred s' hs' hinit
        have hs_lt : s < K.numStates := (hAc.1.2.1 _ hs_ok.2).1
        let p := fun x ↦ decide (x ≠ s') && K.edges.contains (x, s')
        have hflt : (List.range K.numStates).filter p = [s] := by
          have hnodup : ((List.range K.numStates).filter p).Nodup := List.nodup_range.filter _
          have hmem : ∀ x, x ∈ (List.range K.numStates).filter p ↔ x = s := by
            intro x
            simp only [List.mem_filter, List.mem_range, p, Bool.and_eq_true, decide_eq_true_eq,
              List.contains_iff_mem]
            constructor
            · rintro ⟨_, hx⟩; exact huniq x hx
            · rintro rfl; exact ⟨hs_lt, hs_ok⟩
          cases hl : (List.range K.numStates).filter p with
          | nil =>
            have := (hmem s).mpr rfl
            rw [hl] at this
            simp at this
          | cons a as =>
            have ha : a = s := (hmem a).mp (by rw [hl]; simp)
            subst ha
            cases as with
            | nil => rfl
            | cons b bs =>
              have hb : b = a := (hmem b).mp (by rw [hl]; simp)
              rw [hl, List.nodup_cons] at hnodup
              exact (hnodup.1 (by simp [hb])).elim
        rw [List.countP_eq_length_filter, hflt]
        rfl
    · by_cases h2 : e.2 = K.init
      · right
        by_contra h1
        exact hnoIn e.1 h1 (by rwa [← h2])
      · left; exact h2
    · apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, hleaf s hs, List.all_eq_true]
      constructor
      · intro hall e he
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        by_cases he1 : e.1 = s
        · right; exact hall e.2 (by rwa [← he1])
        · left; exact he1
      · intro hall s' hs'
        rcases Bool.or_eq_true_iff.mp (hall (s, s') hs') with hne | heq
        · exact ((of_decide_eq_true hne) rfl).elim
        · exact of_decide_eq_true heq

/-! ### Polynomial-Time Certificates for `isWellFormedBool`, `isAcyclicBool`, `isTreeShapedBool` -/

private theorem computableInPolyTime_kripke_numStates_bin :
    ComputableInPolyTime KripkeStructure.numStates encKripke encNat :=
  (ComputableInPolyTime.length_list_binary (encList encNat)).comp
    computableInPolyTime_kripke_labels

/-- Polynomial-time computability of `isWellFormedBool`. -/
theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encKripke encBool := by
  have hi := computableInPolyTime_kripke_init
  have he := computableInPolyTime_kripke_edges
  have hnU := computableInPolyTime_kripke_numStates
  have hnB := computableInPolyTime_kripke_numStates_bin
  have h1 : ComputableInPolyTime (fun K : KripkeStructure ↦ decide (K.init < K.numStates))
      encKripke encBool :=
    ComputableInPolyTime.binary_lt' hi hnB
  have h2 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        K.edges.all fun e ↦ decide (e.1 < K.numStates) && decide (e.2 < K.numStates))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput he ?_
    have hK := ComputableInPolyTime.fst encKripke (encPair encNat encNat)
    have hE := ComputableInPolyTime.snd encKripke (encPair encNat encNat)
    have hE1 := (ComputableInPolyTime.fst encNat encNat).comp hE
    have hE2 := (ComputableInPolyTime.snd encNat encNat).comp hE
    have hN := hnB.comp hK
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hE1 hN)
      (ComputableInPolyTime.binary_lt' hE2 hN)
  have h3 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).all fun s ↦ K.edges.any fun e ↦ decide (e.1 = s))
      encKripke encBool := by
    have hrange : ComputableInPolyTime (fun K : KripkeStructure ↦ List.range K.numStates)
        encKripke (encList encUnary) :=
      ComputableInPolyTime.range.comp hnU
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hS := ComputableInPolyTime.snd encKripke encUnary
    refine ComputableInPolyTime.anyWithInput (he.comp hK) ?_
    have hSB : ComputableInPolyTime (fun p : (KripkeStructure × ℕ) × (ℕ × ℕ) ↦ p.1.2)
        (encPair (encPair encKripke encUnary) (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (hS.comp (ComputableInPolyTime.fst (encPair encKripke encUnary) (encPair encNat encNat)))
    have hE1 : ComputableInPolyTime (fun p : (KripkeStructure × ℕ) × (ℕ × ℕ) ↦ p.2.1)
        (encPair (encPair encKripke encUnary) (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encKripke encUnary) (encPair encNat encNat))
    exact ComputableInPolyTime.decide_eq' hE1 hSB
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

private theorem computableInPolyTime_kripke_stateRange :
    ComputableInPolyTime (fun K : KripkeStructure ↦ List.range K.numStates)
      encKripke (encList encUnary) :=
  ComputableInPolyTime.range.comp computableInPolyTime_kripke_numStates

private theorem computableInPolyTime_strictAdjMat :
    ComputableInPolyTime strictAdjMat encKripke encBits := by
  have he := computableInPolyTime_kripke_edges
  have hrange := computableInPolyTime_kripke_stateRange
  refine ComputableInPolyTime.flatMapToBitsWithInput hrange ?_
  have hK := ComputableInPolyTime.fst encKripke encUnary
  have hU := ComputableInPolyTime.snd encKripke encUnary
  refine ComputableInPolyTime.mapToBitsWithInput (hrange.comp hK) ?_
  have hKu := ComputableInPolyTime.fst (encPair encKripke encUnary) encUnary
  have hV := ComputableInPolyTime.snd (encPair encKripke encUnary) encUnary
  have hUB : ComputableInPolyTime (fun p : (KripkeStructure × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair encKripke encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hU.comp hKu)
  have hVB : ComputableInPolyTime (fun p : (KripkeStructure × ℕ) × ℕ ↦ p.2)
      (encPair (encPair encKripke encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hV
  have hEdges := he.comp (hK.comp hKu)
  have hmem := ComputableInPolyTime.contains hEdges (hUB.prod hVB)
  have hne := ComputableInPolyTime.decide_ne hUB hVB
  exact ComputableInPolyTime.bool_and' hmem hne

private theorem computableInPolyTime_reachMatStep :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ reachMatStep p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hN := ComputableInPolyTime.fst encUnary encBits
  have hM := ComputableInPolyTime.snd encUnary encBits
  have hR := ComputableInPolyTime.range.comp hN
  refine ComputableInPolyTime.flatMapToBitsWithInput hR ?_
  have hP := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have hU := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  refine ComputableInPolyTime.mapToBitsWithInput (hR.comp hP) ?_
  have hPU := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encUnary
  have hV := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encUnary) encUnary
  have hN' := hN.comp (hP.comp hPU)
  have hM' := hM.comp (hP.comp hPU)
  have hU' := hU.comp hPU
  have hDirect : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD (q.1.2 * q.1.1.1 + q.2) false)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hM'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hU' hN') hV) false
  have hMid : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦
        (List.range q.1.1.1).any fun w ↦
          q.1.1.2.getD (q.1.2 * q.1.1.1 + w) false &&
          q.1.1.2.getD (w * q.1.1.1 + q.2) false)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hN') ?_
    have hQ := ComputableInPolyTime.fst
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary
    have hW := ComputableInPolyTime.snd
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary
    have h1 := ComputableInPolyTime.bitsGetDWithInput (hM'.comp hQ)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hU'.comp hQ) (hN'.comp hQ)) hW) false
    have h2 := ComputableInPolyTime.bitsGetDWithInput (hM'.comp hQ)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hW (hN'.comp hQ)) (hV.comp hQ)) false
    exact ComputableInPolyTime.bool_and' h1 h2
  exact ComputableInPolyTime.bool_or' hDirect hMid

private theorem computableInPolyTime_strictReachMat :
    ComputableInPolyTime strictReachMat encKripke encBits := by
  have hnU := computableInPolyTime_kripke_numStates
  refine ComputableInPolyTime.iterateWith (par := KripkeStructure.numStates)
    (count := KripkeStructure.numStates) (init := strictAdjMat) (step := reachMatStep)
    hnU hnU computableInPolyTime_strictAdjMat computableInPolyTime_reachMatStep
    (bound := fun K ↦ K.numStates * K.numStates) ?_ ?_
  · exact (ComputableInPolyTime.polyBounded hnU).mul (ComputableInPolyTime.polyBounded hnU)
  · intro K i _
    cases i with
    | zero => simp [encBits_apply, length_strictAdjMat]
    | succ i =>
      rw [Function.iterate_succ_apply']
      simp [encBits_apply, length_reachMatStep]

/-- Polynomial-time computability of `isAcyclicBool`. -/
theorem computableInPolyTime_isAcyclicBool :
    ComputableInPolyTime isAcyclicBool encKripke encBool := by
  have he := computableInPolyTime_kripke_edges
  have hnU := computableInPolyTime_kripke_numStates
  have hrange := computableInPolyTime_kripke_stateRange
  have h1 := computableInPolyTime_isWellFormedBool
  have h2 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).all fun s ↦
          !((strictReachMat K).getD (s * K.numStates + s) false))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hS := ComputableInPolyTime.snd encKripke encUnary
    have hMat := computableInPolyTime_strictReachMat.comp hK
    have hIdx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hS (hnU.comp hK)) hS
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hMat hIdx false)
  have h3 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).all fun s ↦
          !(K.edges.contains (s, s)) ||
          K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hS := ComputableInPolyTime.snd encKripke encUnary
    have hSB := ComputableInPolyTime.unary_to_binary.comp hS
    have hL := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (he.comp hK) (hSB.prod hSB))
    have hR : ComputableInPolyTime
        (fun p : KripkeStructure × ℕ ↦
          p.1.edges.all fun e ↦ decide (e.1 ≠ p.2) || decide (e.2 = p.2))
        (encPair encKripke encUnary) encBool := by
      refine ComputableInPolyTime.allWithInput (he.comp hK) ?_
      have hKS := ComputableInPolyTime.fst (encPair encKripke encUnary) (encPair encNat encNat)
      have hE := ComputableInPolyTime.snd (encPair encKripke encUnary) (encPair encNat encNat)
      have hE1 := (ComputableInPolyTime.fst encNat encNat).comp hE
      have hE2 := (ComputableInPolyTime.snd encNat encNat).comp hE
      have hSB' := hSB.comp hKS
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_ne hE1 hSB')
        (ComputableInPolyTime.decide_eq' hE2 hSB')
    exact ComputableInPolyTime.bool_or' hL hR
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

/-- Polynomial-time computability of `isTreeShapedBool`. -/
theorem computableInPolyTime_isTreeShapedBool :
    ComputableInPolyTime isTreeShapedBool encKripke encBool := by
  have hi := computableInPolyTime_kripke_init
  have he := computableInPolyTime_kripke_edges
  have hrange := computableInPolyTime_kripke_stateRange
  have h1 := computableInPolyTime_isAcyclicBool
  have h2 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).all fun s' ↦
          decide (s' = K.init) ||
          decide (((List.range K.numStates).countP fun s ↦
            decide (s ≠ s') && K.edges.contains (s, s')) = 1))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hS' := ComputableInPolyTime.snd encKripke encUnary
    have hS'B := ComputableInPolyTime.unary_to_binary.comp hS'
    have hEqInit := ComputableInPolyTime.decide_eq' hS'B (hi.comp hK)
    have hCount : ComputableInPolyTime
        (fun p : KripkeStructure × ℕ ↦
          (List.range p.1.numStates).countP fun s ↦
            decide (s ≠ p.2) && p.1.edges.contains (s, p.2))
        (encPair encKripke encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (hrange.comp hK) ?_
      have hKS' := ComputableInPolyTime.fst (encPair encKripke encUnary) encUnary
      have hS := ComputableInPolyTime.snd (encPair encKripke encUnary) encUnary
      have hSB := ComputableInPolyTime.unary_to_binary.comp hS
      have hS'B' := hS'B.comp hKS'
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_ne hSB hS'B')
        (ComputableInPolyTime.contains (he.comp (hK.comp hKS')) (hSB.prod hS'B'))
    exact ComputableInPolyTime.bool_or' hEqInit
      (ComputableInPolyTime.unary_eq' hCount (ComputableInPolyTime.const 1))
  have h3 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        K.edges.all fun e ↦ decide (e.2 ≠ K.init) || decide (e.1 = K.init))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput he ?_
    have hK := ComputableInPolyTime.fst encKripke (encPair encNat encNat)
    have hE := ComputableInPolyTime.snd encKripke (encPair encNat encNat)
    have hE1 := (ComputableInPolyTime.fst encNat encNat).comp hE
    have hE2 := (ComputableInPolyTime.snd encNat encNat).comp hE
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_ne hE2 (hi.comp hK))
      (ComputableInPolyTime.decide_eq' hE1 (hi.comp hK))
  have h4 : ComputableInPolyTime
      (fun K : KripkeStructure ↦
        (List.range K.numStates).all fun s ↦
          K.edges.contains (s, s) ==
          K.edges.all fun e ↦ decide (e.1 ≠ s) || decide (e.2 = s))
      encKripke encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hK := ComputableInPolyTime.fst encKripke encUnary
    have hS := ComputableInPolyTime.snd encKripke encUnary
    have hSB := ComputableInPolyTime.unary_to_binary.comp hS
    have hSelf := ComputableInPolyTime.contains (he.comp hK) (hSB.prod hSB)
    have hAll : ComputableInPolyTime
        (fun p : KripkeStructure × ℕ ↦
          p.1.edges.all fun e ↦ decide (e.1 ≠ p.2) || decide (e.2 = p.2))
        (encPair encKripke encUnary) encBool := by
      refine ComputableInPolyTime.allWithInput (he.comp hK) ?_
      have hKS := ComputableInPolyTime.fst (encPair encKripke encUnary) (encPair encNat encNat)
      have hE := ComputableInPolyTime.snd (encPair encKripke encUnary) (encPair encNat encNat)
      have hE1 := (ComputableInPolyTime.fst encNat encNat).comp hE
      have hE2 := (ComputableInPolyTime.snd encNat encNat).comp hE
      have hSB' := hSB.comp hKS
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_ne hE1 hSB')
        (ComputableInPolyTime.decide_eq' hE2 hSB')
    exact (ComputableInPolyTime.decide_eq' hSelf hAll).of_enc_eq fun p ↦ by
      simp only [Function.comp_apply]
      congr 1
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

end Papers.arxiv_2601_12361
