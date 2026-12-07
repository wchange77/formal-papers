module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Capogrosso, Luca Geretti, Marco
   Cristani, Franco Fummi, Tiziano Villa, "HermesBDD: A Multi-Core and Multi-Platform Binary
   Decision Diagram Package", arXiv:2305.00039, https://arxiv.org/abs/2305.00039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00039.ComplementedBDD

import Mathlib.Data.List.Nodup

/-!
# Unique Table, Minato-Canonical References, and Algorithm 2 (`update_utable`)

Formalizes the concrete unique-table representation and Algorithm 2 (`alg:make`,
`main.tex:150-168`) of Capogrosso et al., *HermesBDD: A Multi-Core and Multi-Platform Binary
Decision Diagram Package* (`arXiv:2305.00039`).

## Main definitions

- `NodeEntry`, `UniqueTable`, `ValidRef`, `UniqueTable.Extends`, `UniqueTable.Inv`:
  concrete unique-table representation of Minato-canonical complemented-edge BDDs.
- `UniqueTable.evalTableRef`, `UniqueTable.refLevel`, `UniqueTable.cofactorRef`:
  semantics, variable level, and cofactor extraction on unique-table references.
- `UniqueTable.lookupOrCreate`: atomic lookup-or-insert into the unique table (`main.tex:158`).
- `UniqueTable.updateUtableLiteral`: literal pseudocode of Algorithm 2 (`main.tex:150-165`).
- `UniqueTable.updateUtable`: sharp Minato-canonical repair of Algorithm 2.

## Main results

- `UniqueTable.toCEBDD_isCEROBDD`, `UniqueTable.evalTableRef_injective`: every valid unique
  table induces a Minato-canonical CE-ROBDD and represents distinct Boolean functions by distinct
  references.
- `UniqueTable.evalTableRef_cofactorRef`: exact semantic agreement of `cofactorRef` with
  `cofactor`.
- `alg2_literal_minato_counterexample` and `alg2_literal_semantics_counterexample`: compiling
  counterexamples proving that literal Algorithm 2 (`main.tex:156-159`) violates both Minato's
  `0`-edge constraint (`main.tex:355`) and `ITE` semantics when `is_complemented(e)` holds.
- `UniqueTable.updateUtable_inv`, `UniqueTable.updateUtable_extends`,
  `UniqueTable.updateUtable_validRef`, `UniqueTable.updateUtable_eval`: soundness, canonicity
  preservation, and exact `ITE` semantics of repaired `updateUtable`.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-- A stored BDD node triple `(var, high, low)` in the unique hash table (`main.tex:153, 408`). -/
@[ext]
structure NodeEntry (n : ℕ) where
  /-- Decision variable at this node. -/
  var : Fin n
  /-- High (`1`-branch / `then`) edge. -/
  high : CEEdge ℕ
  /-- Low (`0`-branch / `else`) edge. -/
  low : CEEdge ℕ
  deriving DecidableEq

/-- A concrete unique table storing internal complemented-edge BDD nodes indexed by `ℕ`
(`main.tex:150-168`). -/
@[ext]
structure UniqueTable (n : ℕ) where
  /-- Allocated internal nodes in topological creation order (`id < nodes.length`). -/
  nodes : List (NodeEntry n)
  deriving DecidableEq

/-- Validity of an edge reference into a unique table of size `m`: uses only the `0`-leaf and
every internal vertex index is `< m`. -/
def ValidRef (m : ℕ) (ref : CEEdge ℕ) : Prop :=
  ref.UsesOnlyZeroLeaf ∧ ∀ w : ℕ, ref.target = .inl w → w < m

/-- `ValidRef` guarantees that the edge uses only the `0`-leaf. -/
theorem ValidRef.usesOnlyZeroLeaf {m : ℕ} {ref : CEEdge ℕ} (h : ValidRef m ref) :
    ref.UsesOnlyZeroLeaf := h.1

/-- `ValidRef` bounds any internal node index below `m`. -/
theorem ValidRef.lt_of_inl {m : ℕ} {ref : CEEdge ℕ} (h : ValidRef m ref) {w : ℕ}
    (hw : ref.target = .inl w) : w < m := h.2 w hw

/-- `ValidRef` is monotone in the table size. -/
theorem ValidRef.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {ref : CEEdge ℕ} (h : ValidRef m₁ ref) :
    ValidRef m₂ ref :=
  ⟨h.1, fun w hw ↦ Nat.lt_of_lt_of_le (h.2 w hw) hm⟩

/-- `ValidRef` is preserved by `CEEdge.complement`. -/
theorem ValidRef.complement {m : ℕ} {ref : CEEdge ℕ} (h : ValidRef m ref) :
    ValidRef m ref.complement :=
  ⟨CEEdge.usesOnlyZeroLeaf_complement h.1, fun w hw ↦ h.2 w (by simpa using hw)⟩

/-- `ValidRef` is preserved by replacing the complement bit. -/
theorem ValidRef.withComp {m : ℕ} {ref : CEEdge ℕ} (h : ValidRef m ref) (c : Bool) :
    ValidRef m ⟨ref.target, c⟩ :=
  ⟨CEEdge.usesOnlyZeroLeaf_withComp h.1 c, h.2⟩

/-- `CEEdge.zero` is a valid reference in any unique table. -/
theorem validRef_zero (m : ℕ) : ValidRef m CEEdge.zero :=
  ⟨CEEdge.usesOnlyZeroLeaf_zero, fun _ h ↦ by simp at h⟩

/-- `CEEdge.one` is a valid reference in any unique table. -/
theorem validRef_one (m : ℕ) : ValidRef m CEEdge.one :=
  ⟨CEEdge.usesOnlyZeroLeaf_one, fun _ h ↦ by simp at h⟩

namespace UniqueTable

variable {n : ℕ}

/-- The empty unique table with zero internal nodes. -/
def empty (n : ℕ) : UniqueTable n := ⟨[]⟩

/-- Monotone extension relation between unique tables: every existing node index keeps its
identical entry. -/
def Extends (ut ut' : UniqueTable n) : Prop :=
  ut.nodes.length ≤ ut'.nodes.length ∧
    ∀ id : ℕ, id < ut.nodes.length → ut'.nodes[id]? = ut.nodes[id]?

/-- `Extends` implies non-decreasing node count. -/
theorem Extends.length_le {ut ut' : UniqueTable n} (h : ut.Extends ut') :
    ut.nodes.length ≤ ut'.nodes.length := h.1

/-- `Extends` preserves every existing node lookup. -/
theorem Extends.getElem?_eq {ut ut' : UniqueTable n} (h : ut.Extends ut') {id : ℕ}
    (hid : id < ut.nodes.length) : ut'.nodes[id]? = ut.nodes[id]? := h.2 id hid

/-- `Extends` is reflexive. -/
theorem Extends.refl (ut : UniqueTable n) : ut.Extends ut := ⟨le_rfl, fun _ _ ↦ rfl⟩

/-- `Extends` is transitive. -/
theorem Extends.trans {ut₁ ut₂ ut₃ : UniqueTable n}
    (h₁₂ : ut₁.Extends ut₂) (h₂₃ : ut₂.Extends ut₃) : ut₁.Extends ut₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, fun id hid ↦
    (h₂₃.2 id (Nat.lt_of_lt_of_le hid h₁₂.1)).trans (h₁₂.2 id hid)⟩

/-- Minato-canonical unique-table invariant: every node has strictly smaller child IDs (acyclic
topological order), strictly increasing variables, no redundant nodes, uncomplemented `0`-edges,
only `0`-leaves, and no duplicate entries. -/
structure Inv (ut : UniqueTable n) : Prop where
  /-- High edges of node `id` point only to earlier nodes (`< id`) or the `0`-leaf. -/
  valid_high : ∀ (id : ℕ) (e : NodeEntry n), ut.nodes[id]? = some e → ValidRef id e.high
  /-- Low edges of node `id` point only to earlier nodes (`< id`) or the `0`-leaf. -/
  valid_low : ∀ (id : ℕ) (e : NodeEntry n), ut.nodes[id]? = some e → ValidRef id e.low
  /-- High internal children have strictly larger variable index. -/
  ordered_high : ∀ (id : ℕ) (e : NodeEntry n) (w : ℕ) (ew : NodeEntry n),
    ut.nodes[id]? = some e → e.high.target = .inl w → ut.nodes[w]? = some ew → e.var < ew.var
  /-- Low internal children have strictly larger variable index. -/
  ordered_low : ∀ (id : ℕ) (e : NodeEntry n) (w : ℕ) (ew : NodeEntry n),
    ut.nodes[id]? = some e → e.low.target = .inl w → ut.nodes[w]? = some ew → e.var < ew.var
  /-- Rule 1: no redundant nodes (`high ≠ low`). -/
  no_redundant : ∀ (id : ℕ) (e : NodeEntry n), ut.nodes[id]? = some e → e.high ≠ e.low
  /-- Minato constraint 2: no complemented `0`-edges (`low.comp = false`). -/
  no_comp_low : ∀ (id : ℕ) (e : NodeEntry n), ut.nodes[id]? = some e → e.low.comp = false
  /-- Rule 2: no duplicate entries in the unique table. -/
  nodup : ut.nodes.Nodup

/-- The empty unique table satisfies `Inv`. -/
theorem inv_empty (n : ℕ) : (UniqueTable.empty n).Inv where
  valid_high _ _ h := by cases h
  valid_low _ _ h := by cases h
  ordered_high _ _ _ _ h := by cases h
  ordered_low _ _ _ _ h := by cases h
  no_redundant _ _ h := by cases h
  no_comp_low _ _ h := by cases h
  nodup := List.nodup_nil

private def evalNodeAux (ut : UniqueTable n) (a : BitString n) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, id =>
    match ut.nodes[id]? with
    | none => false
    | some entry =>
      let child := cond (a entry.var) entry.high entry.low
      xor child.comp (match child.target with
        | .inr c => c
        | .inl w => evalNodeAux ut a k w)

/-- Evaluate a `CEEdge ℕ` reference in a unique table `ut` on assignment `a`. -/
def evalTableRef (ut : UniqueTable n) (ref : CEEdge ℕ) : BooleanFunction n :=
  fun a ↦ xor ref.comp (match ref.target with
    | .inr c => c
    | .inl id => evalNodeAux ut a (id + 1) id)

/-- Evaluating `CEEdge.zero` in any unique table yields `bfFalse n`. -/
@[simp] theorem evalTableRef_zero (ut : UniqueTable n) :
    ut.evalTableRef CEEdge.zero = bfFalse n := by
  funext a
  simp [evalTableRef]

/-- Evaluating `CEEdge.one` in any unique table yields `bfTrue n`. -/
@[simp] theorem evalTableRef_one (ut : UniqueTable n) :
    ut.evalTableRef CEEdge.one = bfTrue n := by
  funext a
  simp [evalTableRef]

/-- Complementing a reference negates its unique-table evaluation. -/
theorem evalTableRef_complement (ut : UniqueTable n) (ref : CEEdge ℕ) :
    ut.evalTableRef ref.complement = bfNot (ut.evalTableRef ref) := by
  funext a
  simp only [evalTableRef, CEEdge.target_complement, CEEdge.comp_complement, bfNot_eval]
  cases ref.comp <;> cases (match ref.target with | .inr c => c | .inl id => _) <;> rfl

/-- Shifting the complement bit of a reference by `c` XORs the output with `c`. -/
theorem evalTableRef_xor_comp (ut : UniqueTable n) (ref : CEEdge ℕ) (c : Bool) (a : BitString n) :
    ut.evalTableRef ⟨ref.target, xor c ref.comp⟩ a = xor c (ut.evalTableRef ref a) := by
  simp only [evalTableRef]
  cases c <;> cases ref.comp <;>
    cases (match ref.target with | .inr b => b | .inl id => _) <;> rfl

private theorem evalNodeAux_indep {ut : UniqueTable n} (hut : ut.Inv) (a : BitString n) :
    ∀ (k₁ k₂ id : ℕ), id < k₁ → id < k₂ → id < ut.nodes.length →
      evalNodeAux ut a k₁ id = evalNodeAux ut a k₂ id := by
  intro k₁
  induction k₁ with
  | zero => intro _ _ h; omega
  | succ k₁ ih =>
    intro k₂ id hid₁ hid₂ hlen
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [evalNodeAux]
      cases hget : ut.nodes[id]? with
      | none => rfl
      | some entry =>
        simp only []
        cases hbit : a entry.var
        · simp only [Bool.cond_false]
          congr 1
          cases ht : entry.low.target with
          | inr c => rfl
          | inl w =>
            have hw : w < id := (hut.valid_low id entry hget).2 w ht
            exact ih k₂ w (by omega) (by omega) (lt_trans hw hlen)
        · simp only [Bool.cond_true]
          congr 1
          cases ht : entry.high.target with
          | inr c => rfl
          | inl w =>
            have hw : w < id := (hut.valid_high id entry hget).2 w ht
            exact ih k₂ w (by omega) (by omega) (lt_trans hw hlen)

/-- Unfolding rule for evaluating an internal unique-table reference under `Inv`. -/
theorem evalTableRef_inl {ut : UniqueTable n} (hut : ut.Inv) {id : ℕ} {entry : NodeEntry n}
    (hget : ut.nodes[id]? = some entry) (comp : Bool) (a : BitString n) :
    ut.evalTableRef ⟨.inl id, comp⟩ a =
      xor comp
        (cond (a entry.var) (ut.evalTableRef entry.high a) (ut.evalTableRef entry.low a)) := by
  have hlen : id < ut.nodes.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
    cases hget
  simp only [evalTableRef, evalNodeAux, hget]
  congr 1
  cases hbit : a entry.var
  · simp only [Bool.cond_false]
    congr 1
    cases ht : entry.low.target with
    | inr c => rfl
    | inl w =>
      have hw : w < id := (hut.valid_low id entry hget).2 w ht
      exact evalNodeAux_indep hut a id (w + 1) w hw (Nat.lt_succ_self w) (lt_trans hw hlen)
  · simp only [Bool.cond_true]
    congr 1
    cases ht : entry.high.target with
    | inr c => rfl
    | inl w =>
      have hw : w < id := (hut.valid_high id entry hget).2 w ht
      exact evalNodeAux_indep hut a id (w + 1) w hw (Nat.lt_succ_self w) (lt_trans hw hlen)

/-- An internal unique-table node evaluates to the `ITE` of its variable and children. -/
theorem evalTableRef_inl_eq_iteOp {ut : UniqueTable n} (hut : ut.Inv) {id : ℕ}
    {entry : NodeEntry n} (hget : ut.nodes[id]? = some entry) :
    ut.evalTableRef ⟨.inl id, false⟩ =
      iteOp (bfVar entry.var) (ut.evalTableRef entry.high) (ut.evalTableRef entry.low) := by
  funext a
  rw [evalTableRef_inl hut hget false a, Bool.false_xor, iteOp_eval, bfVar_eval]

private theorem evalNodeAux_of_extends {ut ut' : UniqueTable n} (hut : ut.Inv)
    (hext : ut.Extends ut') (a : BitString n) :
    ∀ (k id : ℕ), id < k → id < ut.nodes.length →
      evalNodeAux ut' a k id = evalNodeAux ut a k id := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro id hid hlen
    simp only [evalNodeAux, hext.2 id hlen]
    cases hget : ut.nodes[id]? with
    | none => rfl
    | some entry =>
      simp only []
      cases hbit : a entry.var
      · simp only [Bool.cond_false]
        congr 1
        cases ht : entry.low.target with
        | inr c => rfl
        | inl w =>
          have hw : w < id := (hut.valid_low id entry hget).2 w ht
          exact ih w (by omega) (lt_trans hw hlen)
      · simp only [Bool.cond_true]
        congr 1
        cases ht : entry.high.target with
        | inr c => rfl
        | inl w =>
          have hw : w < id := (hut.valid_high id entry hget).2 w ht
          exact ih w (by omega) (lt_trans hw hlen)

/-- Monotone table extensions preserve the semantics of all previously valid references. -/
theorem evalTableRef_of_extends {ut ut' : UniqueTable n} (hut : ut.Inv)
    (hext : ut.Extends ut') {ref : CEEdge ℕ} (href : ValidRef ut.nodes.length ref) :
    ut'.evalTableRef ref = ut.evalTableRef ref := by
  funext a
  simp only [evalTableRef]
  congr 1
  cases ht : ref.target with
  | inr c => rfl
  | inl id =>
    exact evalNodeAux_of_extends hut hext a (id + 1) id (Nat.lt_succ_self id) (href.2 id ht)

/-- Extract the underlying `CEBDD n (Fin ut.nodes.length)` from a valid unique table. -/
def toCEBDD (ut : UniqueTable n) (hut : ut.Inv) : CEBDD n (Fin ut.nodes.length) where
  var u := ut.nodes[u.val].var
  high u :=
    let e := ut.nodes[u.val]
    match ht : e.high.target with
    | .inr c => ⟨.inr c, e.high.comp⟩
    | .inl w =>
      ⟨.inl ⟨w, lt_trans ((hut.valid_high u.val e (List.getElem?_eq_getElem u.isLt)).2 w ht)
        u.isLt⟩, e.high.comp⟩
  low u :=
    let e := ut.nodes[u.val]
    match ht : e.low.target with
    | .inr c => ⟨.inr c, e.low.comp⟩
    | .inl w =>
      ⟨.inl ⟨w, lt_trans ((hut.valid_low u.val e (List.getElem?_eq_getElem u.isLt)).2 w ht)
        u.isLt⟩, e.low.comp⟩

/-- Embed a valid `CEEdge ℕ` reference into `CEEdge (Fin ut.nodes.length)`. -/
def toCEEdge {ut : UniqueTable n} (ref : CEEdge ℕ) (href : ValidRef ut.nodes.length ref) :
    CEEdge (Fin ut.nodes.length) :=
  match ht : ref.target with
  | .inr c => ⟨.inr c, ref.comp⟩
  | .inl w => ⟨.inl ⟨w, href.2 w ht⟩, ref.comp⟩

/-- Every valid unique table defines a Minato-canonical `CE-ROBDD`. -/
theorem toCEBDD_isCEROBDD (ut : UniqueTable n) (hut : ut.Inv) :
    (ut.toCEBDD hut).IsCEROBDD where
  ordered :=
    { high_lt := fun u w h ↦ by
        simp only [toCEBDD] at h ⊢
        split at h
        · cases h
        · rename_i w' ht
          cases h
          exact hut.ordered_high u.val _ w' _ (List.getElem?_eq_getElem u.isLt) ht
            (List.getElem?_eq_getElem _)
      low_lt := fun u w h ↦ by
        simp only [toCEBDD] at h ⊢
        split at h
        · cases h
        · rename_i w' ht
          cases h
          exact hut.ordered_low u.val _ w' _ (List.getElem?_eq_getElem u.isLt) ht
            (List.getElem?_eq_getElem _) }
  reduced :=
    { no_redundant := fun u h ↦ by
        have h' : ut.nodes[u.val].high = ut.nodes[u.val].low := by
          have ht := congrArg CEEdge.target h
          have hc := congrArg CEEdge.comp h
          simp only [toCEBDD] at ht hc
          apply CEEdge.ext
          · split at ht <;> split at ht <;> simp_all
          · split at hc <;> split at hc <;> simp_all
        exact hut.no_redundant u.val _ (List.getElem?_eq_getElem u.isLt) h'
      no_duplicate := fun u₁ u₂ hvar hhi hlo ↦ by
        have hent : ut.nodes[u₁.val] = ut.nodes[u₂.val] := by
          apply NodeEntry.ext hvar
          · have ht := congrArg CEEdge.target hhi
            have hc := congrArg CEEdge.comp hhi
            simp only [toCEBDD] at ht hc
            apply CEEdge.ext
            · split at ht <;> split at ht <;> simp_all
            · split at hc <;> split at hc <;> simp_all
          · have ht := congrArg CEEdge.target hlo
            have hc := congrArg CEEdge.comp hlo
            simp only [toCEBDD] at ht hc
            apply CEEdge.ext
            · split at ht <;> split at ht <;> simp_all
            · split at hc <;> split at hc <;> simp_all
        exact Fin.ext ((List.Nodup.getElem_inj_iff hut.nodup).mp hent) }
  minato :=
    { only_zero_leaf_high := fun u ↦ by
        rw [CEEdge.usesOnlyZeroLeaf_iff]
        intro c hc
        simp only [toCEBDD] at hc
        split at hc
        · rename_i c' ht
          cases hc
          exact ((CEEdge.usesOnlyZeroLeaf_iff _).mp
            (hut.valid_high u.val _ (List.getElem?_eq_getElem u.isLt)).1) _ ht
        · cases hc
      only_zero_leaf_low := fun u ↦ by
        rw [CEEdge.usesOnlyZeroLeaf_iff]
        intro c hc
        simp only [toCEBDD] at hc
        split at hc
        · rename_i c' ht
          cases hc
          exact ((CEEdge.usesOnlyZeroLeaf_iff _).mp
            (hut.valid_low u.val _ (List.getElem?_eq_getElem u.isLt)).1) _ ht
        · cases hc
      no_comp_low := fun u ↦ by
        simp only [toCEBDD]
        split <;> exact hut.no_comp_low u.val _ (List.getElem?_eq_getElem u.isLt) }

private theorem evalEdge_toCEBDD_eq_evalTableRef {ut : UniqueTable n} (hut : ut.Inv) :
    ∀ (k : ℕ) (ref : CEEdge ℕ) (href : ValidRef ut.nodes.length ref),
      n - (ut.toCEBDD hut).edgeLevel (toCEEdge ref href) ≤ k →
      (ut.toCEBDD hut).evalEdge (ut.toCEBDD_isCEROBDD hut).ordered (toCEEdge ref href) =
        ut.evalTableRef ref := by
  intro k
  induction k with
  | zero =>
    intro ref href hk
    rcases ref with ⟨t, comp⟩
    cases t with
    | inr c =>
      funext a
      simp [toCEEdge, evalTableRef]
    | inl id =>
      have hid := href.2 id rfl
      have hlt := ((ut.toCEBDD hut).var ⟨id, hid⟩).isLt
      simp only [toCEEdge, CEBDD.edgeLevel_inl] at hk
      omega
  | succ k ih =>
    intro ref href hk
    rcases ref with ⟨t, comp⟩
    cases t with
    | inr c =>
      funext a
      simp [toCEEdge, evalTableRef]
    | inl id =>
      have hid := href.2 id rfl
      have hget : ut.nodes[id]? = some ut.nodes[id] := List.getElem?_eq_getElem hid
      have hhi_valid : ValidRef ut.nodes.length ut.nodes[id].high :=
        (hut.valid_high id _ hget).mono (le_of_lt hid)
      have hlo_valid : ValidRef ut.nodes.length ut.nodes[id].low :=
        (hut.valid_low id _ hget).mono (le_of_lt hid)
      have hhi_eq_edge : (ut.toCEBDD hut).high ⟨id, hid⟩ =
          toCEEdge ut.nodes[id].high hhi_valid := by
        simp only [toCEBDD, toCEEdge]
      have hlo_eq_edge : (ut.toCEBDD hut).low ⟨id, hid⟩ =
          toCEEdge ut.nodes[id].low hlo_valid := by
        simp only [toCEBDD, toCEEdge]
      simp only [toCEEdge, CEBDD.edgeLevel_inl] at hk
      have hhi_eval := ih ut.nodes[id].high hhi_valid (by
        rw [← hhi_eq_edge]
        exact CEBDD.sub_edgeLevel_high_le (ut.toCEBDD_isCEROBDD hut).ordered ⟨id, hid⟩ hk)
      have hlo_eval := ih ut.nodes[id].low hlo_valid (by
        rw [← hlo_eq_edge]
        exact CEBDD.sub_edgeLevel_low_le (ut.toCEBDD_isCEROBDD hut).ordered ⟨id, hid⟩ hk)
      funext a
      simp only [toCEEdge]
      rw [CEBDD.evalEdge_inl (ut.toCEBDD_isCEROBDD hut).ordered ⟨id, hid⟩ comp a,
        evalTableRef_inl hut hget comp a, hhi_eq_edge, hlo_eq_edge, hhi_eval, hlo_eval]
      rfl

/-- **Evaluation bridge**: `toCEBDD` evaluates identically to `evalTableRef`. -/
theorem evalEdge_toCEBDD {ut : UniqueTable n} (hut : ut.Inv) (ref : CEEdge ℕ)
    (href : ValidRef ut.nodes.length ref) :
    (ut.toCEBDD hut).evalEdge (ut.toCEBDD_isCEROBDD hut).ordered (toCEEdge ref href) =
      ut.evalTableRef ref :=
  evalEdge_toCEBDD_eq_evalTableRef hut n ref href (Nat.sub_le _ _)

/-- `toCEEdge` preserves Minato's `0`-leaf constraint. -/
theorem toCEEdge_usesOnlyZeroLeaf {ut : UniqueTable n} {ref : CEEdge ℕ}
    (href : ValidRef ut.nodes.length ref) : (toCEEdge ref href).UsesOnlyZeroLeaf := by
  rw [CEEdge.usesOnlyZeroLeaf_iff]
  intro c hc
  simp only [toCEEdge] at hc
  split at hc
  · rename_i c' ht
    cases hc
    exact ((CEEdge.usesOnlyZeroLeaf_iff _).mp href.1) _ ht
  · cases hc

/-- **Canonicity of unique-table references**: in any valid unique table, two valid references
represent the same Boolean function iff they are identical. -/
theorem evalTableRef_injective {ut : UniqueTable n} (hut : ut.Inv)
    {r₁ r₂ : CEEdge ℕ} (hr₁ : ValidRef ut.nodes.length r₁) (hr₂ : ValidRef ut.nodes.length r₂)
    (heq : ut.evalTableRef r₁ = ut.evalTableRef r₂) : r₁ = r₂ := by
  have hce : (ut.toCEBDD hut).evalEdge (ut.toCEBDD_isCEROBDD hut).ordered (toCEEdge r₁ hr₁) =
      (ut.toCEBDD hut).evalEdge (ut.toCEBDD_isCEROBDD hut).ordered (toCEEdge r₂ hr₂) := by
    rw [evalEdge_toCEBDD hut r₁ hr₁, evalEdge_toCEBDD hut r₂ hr₂, heq]
  have heq_ce := CEBDD.evalEdge_injective_of_isCEROBDD (ut.toCEBDD_isCEROBDD hut)
    (toCEEdge_usesOnlyZeroLeaf hr₁) (toCEEdge_usesOnlyZeroLeaf hr₂) hce
  rcases r₁ with ⟨t₁, c₁⟩
  rcases r₂ with ⟨t₂, c₂⟩
  have ht := congrArg CEEdge.target heq_ce
  have hc := congrArg CEEdge.comp heq_ce
  simp only [toCEEdge] at ht hc
  apply CEEdge.ext
  · cases t₁ <;> cases t₂ <;> simp_all
  · cases t₁ <;> cases t₂ <;> simp_all

/-! ### Variable level and cofactor extraction on unique-table references -/

/-- Variable level of a unique-table reference (`entry.var.val` for internal nodes, `n` for leaves
or out-of-bounds indices). -/
def refLevel (ut : UniqueTable n) (ref : CEEdge ℕ) : ℕ :=
  match ref.target with
  | .inr _ => n
  | .inl id =>
    match ut.nodes[id]? with
    | none => n
    | some entry => entry.var.val

/-- Level of an internal node reference equals the stored entry's variable index. -/
theorem refLevel_inl_eq {ut : UniqueTable n} {id : ℕ} {cf : Bool} {e : NodeEntry n}
    (hget : ut.nodes[id]? = some e) : ut.refLevel ⟨.inl id, cf⟩ = e.var.val := by
  simp [refLevel, hget]

/-- Level of a reference is preserved by `complement`. -/
@[simp] theorem refLevel_complement (ut : UniqueTable n) (ref : CEEdge ℕ) :
    ut.refLevel ref.complement = ut.refLevel ref := by
  simp [refLevel]

/-- Level of `CEEdge.zero` is `n`. -/
@[simp] theorem refLevel_zero (ut : UniqueTable n) : ut.refLevel CEEdge.zero = n := by
  simp [refLevel]

/-- Level of `CEEdge.one` is `n`. -/
@[simp] theorem refLevel_one (ut : UniqueTable n) : ut.refLevel CEEdge.one = n := by
  simp [refLevel]

/-- Level of any reference is at most `n`. -/
theorem refLevel_le (ut : UniqueTable n) (ref : CEEdge ℕ) : ut.refLevel ref ≤ n := by
  unfold refLevel
  cases ref.target with
  | inr _ => exact le_rfl
  | inl id =>
    simp only []
    cases ut.nodes[id]? with
    | none => exact le_rfl
    | some entry => exact Nat.le_of_lt entry.var.isLt

/-- Monotone table extensions preserve `refLevel` for all valid references. -/
theorem refLevel_of_extends {ut ut' : UniqueTable n} (hext : ut.Extends ut')
    {ref : CEEdge ℕ} (href : ValidRef ut.nodes.length ref) :
    ut'.refLevel ref = ut.refLevel ref := by
  unfold refLevel
  cases ht : ref.target with
  | inr _ => rfl
  | inl id =>
    have hget := hext.2 id (href.2 id ht)
    simp only [hget]

/-- Extract the cofactor reference of `ref` with respect to variable `x` and bit `b`, assuming
`x.val ≤ ut.refLevel ref` (the standard top-variable precondition in `ITE`). -/
def cofactorRef (ut : UniqueTable n) (ref : CEEdge ℕ) (x : Fin n) (b : Bool) : CEEdge ℕ :=
  match ref.target with
  | .inr _ => ref
  | .inl id =>
    match ut.nodes[id]? with
    | none => ref
    | some entry =>
      if entry.var = x then
        let child := cond b entry.high entry.low
        ⟨child.target, xor ref.comp child.comp⟩
      else
        ref

/-- `cofactorRef` produces a valid reference in the same table. -/
theorem validRef_cofactorRef {ut : UniqueTable n} (hut : ut.Inv) {ref : CEEdge ℕ}
    (href : ValidRef ut.nodes.length ref) (x : Fin n) (b : Bool) :
    ValidRef ut.nodes.length (ut.cofactorRef ref x b) := by
  unfold cofactorRef
  cases ht : ref.target with
  | inr _ => exact href
  | inl id =>
    simp only []
    cases hget : ut.nodes[id]? with
    | none => exact href
    | some entry =>
      simp only []
      split_ifs with hv
      · have hid := href.2 id ht
        cases b
        · exact ((hut.valid_low id entry hget).mono (le_of_lt hid)).withComp _
        · exact ((hut.valid_high id entry hget).mono (le_of_lt hid)).withComp _
      · exact href

/-- Taking `cofactorRef` at `x` with `x.val ≤ ut.refLevel ref` strictly increases `refLevel`
past `x.val`. -/
theorem lt_refLevel_cofactorRef {ut : UniqueTable n} (hut : ut.Inv) {ref : CEEdge ℕ}
    {x : Fin n} (hx : x.val ≤ ut.refLevel ref) (b : Bool) :
    x.val < ut.refLevel (ut.cofactorRef ref x b) := by
  unfold cofactorRef
  cases ht : ref.target with
  | inr _ =>
    have hlv : ut.refLevel ref = n := by simp [refLevel, ht]
    rw [hlv]
    exact x.isLt
  | inl id =>
    simp only []
    cases hget : ut.nodes[id]? with
    | none =>
      have hlv : ut.refLevel ref = n := by simp [refLevel, ht, hget]
      rw [hlv]
      exact x.isLt
    | some entry =>
      have hlv : ut.refLevel ref = entry.var.val := by simp [refLevel, ht, hget]
      simp only []
      split_ifs with hv
      · subst hv
        cases b
        · simp only [Bool.cond_false, refLevel]
          cases hct : entry.low.target with
          | inr _ => exact entry.var.isLt
          | inl w =>
            simp only []
            cases hw : ut.nodes[w]? with
            | none => exact entry.var.isLt
            | some ew => exact hut.ordered_low id entry w ew hget hct hw
        · simp only [Bool.cond_true, refLevel]
          cases hct : entry.high.target with
          | inr _ => exact entry.var.isLt
          | inl w =>
            simp only []
            cases hw : ut.nodes[w]? with
            | none => exact entry.var.isLt
            | some ew => exact hut.ordered_high id entry w ew hget hct hw
      · rw [hlv] at hx ⊢
        have hne : entry.var.val ≠ x.val := fun h ↦ hv (Fin.ext h)
        omega

private theorem edgeLevel_toCEEdge {ut : UniqueTable n} (hut : ut.Inv) (ref : CEEdge ℕ)
    (href : ValidRef ut.nodes.length ref) :
    (ut.toCEBDD hut).edgeLevel (toCEEdge ref href) = ut.refLevel ref := by
  rcases ref with ⟨t, comp⟩
  cases t with
  | inr c => simp [toCEEdge, refLevel]
  | inl w =>
    have hw := href.2 w rfl
    simp [toCEEdge, refLevel, toCEBDD, List.getElem?_eq_getElem hw]

/-- Semantic correctness of `cofactorRef`: when `x.val ≤ ut.refLevel ref`, evaluating
`ut.cofactorRef ref x b` computes the exact cofactor `cofactor (ut.evalTableRef ref) x b`. -/
theorem evalTableRef_cofactorRef {ut : UniqueTable n} (hut : ut.Inv) {ref : CEEdge ℕ}
    (href : ValidRef ut.nodes.length ref) {x : Fin n} (hx : x.val ≤ ut.refLevel ref) (b : Bool) :
    ut.evalTableRef (ut.cofactorRef ref x b) = cofactor (ut.evalTableRef ref) x b := by
  have hce := evalEdge_toCEBDD hut ref href
  unfold cofactorRef
  cases ht : ref.target with
  | inr c =>
    funext a
    simp [evalTableRef, ht]
  | inl id =>
    have hid := href.2 id ht
    have hget : ut.nodes[id]? = some ut.nodes[id] := List.getElem?_eq_getElem hid
    simp only [hget]
    split_ifs with hv
    · have href_eq : ref = ⟨.inl id, ref.comp⟩ := CEEdge.ext ht rfl
      have hchild_valid : ValidRef ut.nodes.length (cond b ut.nodes[id].high ut.nodes[id].low) := by
        cases b
        · exact (hut.valid_low id _ hget).mono (le_of_lt hid)
        · exact (hut.valid_high id _ hget).mono (le_of_lt hid)
      have hchild_lt : x.val < ut.refLevel (cond b ut.nodes[id].high ut.nodes[id].low) := by
        rw [← hv]
        cases b
        · simp only [Bool.cond_false, refLevel]
          cases hct : ut.nodes[id].low.target with
          | inr _ => exact ut.nodes[id].var.isLt
          | inl w =>
            simp only []
            cases hw : ut.nodes[w]? with
            | none => exact ut.nodes[id].var.isLt
            | some ew => exact hut.ordered_low id _ w ew hget hct hw
        · simp only [Bool.cond_true, refLevel]
          cases hct : ut.nodes[id].high.target with
          | inr _ => exact ut.nodes[id].var.isLt
          | inl w =>
            simp only []
            cases hw : ut.nodes[w]? with
            | none => exact ut.nodes[id].var.isLt
            | some ew => exact hut.ordered_high id _ w ew hget hct hw
      have hnd : ¬DependsOn (ut.evalTableRef (cond b ut.nodes[id].high ut.nodes[id].low)) x := by
        rw [← evalEdge_toCEBDD hut _ hchild_valid]
        apply CEBDD.not_dependsOn_evalEdge_of_lt (ut.toCEBDD_isCEROBDD hut).ordered
        rw [edgeLevel_toCEEdge hut _ hchild_valid]
        exact hchild_lt
      funext a
      have hcf := congrFun (cofactor_eq_self_of_not_dependsOn hnd b) a
      simp only [cofactor_eval] at hcf
      have heval_ref : ut.evalTableRef ref (Function.update a x b) =
          xor ref.comp
            (cond b (ut.evalTableRef ut.nodes[id].high (Function.update a x b))
              (ut.evalTableRef ut.nodes[id].low (Function.update a x b))) := by
        conv_lhs => rw [href_eq]
        rw [evalTableRef_inl hut hget ref.comp, hv, Function.update_self]
      rw [cofactor_eval, heval_ref, evalTableRef_xor_comp]
      congr 1
      cases b
      · simpa only [Bool.cond_false] using hcf.symm
      · simpa only [Bool.cond_true] using hcf.symm
    · have hlt : x.val < (ut.toCEBDD hut).edgeLevel (toCEEdge ref href) := by
        rw [edgeLevel_toCEEdge hut ref href]
        have hlv : ut.refLevel ref = ut.nodes[id].var.val := by simp [refLevel, ht, hget]
        rw [hlv] at hx ⊢
        have hne : ut.nodes[id].var.val ≠ x.val := fun h ↦ hv (Fin.ext h)
        omega
      have hnd : ¬DependsOn (ut.evalTableRef ref) x := by
        rw [← hce]
        exact CEBDD.not_dependsOn_evalEdge_of_lt (ut.toCEBDD_isCEROBDD hut).ordered _ hlt
      exact (cofactor_eq_self_of_not_dependsOn hnd b).symm

/-- For an internal node entry at `id`, the positive and negative cofactors at `entry.var` equal
the evaluations of its high and low children respectively. -/
theorem cofactor_evalTableRef_inl {ut : UniqueTable n} (hut : ut.Inv) {id : ℕ}
    {entry : NodeEntry n} (hget : ut.nodes[id]? = some entry) (b : Bool) :
    cofactor (ut.evalTableRef ⟨.inl id, false⟩) entry.var b =
      ut.evalTableRef (cond b entry.high entry.low) := by
  have hid : id < ut.nodes.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
    cases hget
  have href : ValidRef ut.nodes.length ⟨.inl id, false⟩ :=
    ⟨CEEdge.usesOnlyZeroLeaf_inl _ _, fun w hw ↦ by cases hw; exact hid⟩
  have hlv : entry.var.val ≤ ut.refLevel ⟨.inl id, false⟩ := by
    rw [refLevel_inl_eq hget]
  rw [← evalTableRef_cofactorRef hut href hlv b]
  simp only [cofactorRef, hget, ↓reduceIte, Bool.false_xor]

/-! ### Lookup-or-create and Algorithm 2 (`alg:make`, `main.tex:150-168`) -/

private def findEntryAux {n : ℕ} (entry : NodeEntry n) : List (NodeEntry n) → ℕ → Option ℕ
  | [], _ => none
  | e :: rest, idx => if e = entry then some idx else findEntryAux entry rest (idx + 1)

private theorem findEntryAux_some {n : ℕ} (entry : NodeEntry n) :
    ∀ (l : List (NodeEntry n)) (base id : ℕ),
      findEntryAux entry l base = some id →
      base ≤ id ∧ id - base < l.length ∧ l[id - base]? = some entry := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons e rest ih =>
    intro base id h
    simp only [findEntryAux] at h
    split_ifs at h with heq
    · cases h
      exact ⟨le_rfl, by simp, by simp [heq]⟩
    · obtain ⟨hge, hlt, hget⟩ := ih (base + 1) id h
      refine ⟨by omega, by simp; omega, ?_⟩
      have hsub : id - base = (id - (base + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

private theorem findEntryAux_none {n : ℕ} (entry : NodeEntry n) :
    ∀ (l : List (NodeEntry n)) (base : ℕ),
      findEntryAux entry l base = none → entry ∉ l := by
  intro l
  induction l with
  | nil => intro _ _; exact List.not_mem_nil
  | cons e rest ih =>
    intro base h
    simp only [findEntryAux] at h
    by_cases heq : e = entry
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact heq rfl
      · exact ih (base + 1) h hmem'

/-- Atomic lookup-or-create into the unique table (`main.tex:158, 162, 179`). -/
def lookupOrCreate (ut : UniqueTable n) (entry : NodeEntry n) : UniqueTable n × ℕ :=
  match findEntryAux entry ut.nodes 0 with
  | some id => (ut, id)
  | none => (⟨ut.nodes ++ [entry]⟩, ut.nodes.length)

/-- `lookupOrCreate` extends the unique table. -/
theorem lookupOrCreate_extends (ut : UniqueTable n) (entry : NodeEntry n) :
    ut.Extends (ut.lookupOrCreate entry).1 := by
  unfold lookupOrCreate
  cases findEntryAux entry ut.nodes 0 with
  | some _ => exact Extends.refl ut
  | none => exact ⟨by simp, fun id hid ↦ List.getElem?_append_left hid⟩

/-- `lookupOrCreate` returns a valid index storing `entry`. -/
theorem lookupOrCreate_getElem (ut : UniqueTable n) (entry : NodeEntry n) :
    (ut.lookupOrCreate entry).2 < (ut.lookupOrCreate entry).1.nodes.length ∧
      (ut.lookupOrCreate entry).1.nodes[(ut.lookupOrCreate entry).2]? = some entry := by
  unfold lookupOrCreate
  cases hf : findEntryAux entry ut.nodes 0 with
  | some id =>
    obtain ⟨_, hlt, hget⟩ := findEntryAux_some entry ut.nodes 0 id hf
    simp only [Nat.sub_zero] at hlt hget
    exact ⟨hlt, hget⟩
  | none => exact ⟨by simp, by simp⟩

/-- `lookupOrCreate` preserves `Inv` whenever `entry` satisfies the local ordering, reduction,
and Minato invariants over `ut`. -/
theorem lookupOrCreate_inv {ut : UniqueTable n} (hut : ut.Inv) (entry : NodeEntry n)
    (hhi_valid : ValidRef ut.nodes.length entry.high)
    (hlo_valid : ValidRef ut.nodes.length entry.low)
    (hhi_ord : ∀ w ew, entry.high.target = .inl w → ut.nodes[w]? = some ew → entry.var < ew.var)
    (hlo_ord : ∀ w ew, entry.low.target = .inl w → ut.nodes[w]? = some ew → entry.var < ew.var)
    (hred : entry.high ≠ entry.low) (hlo_comp : entry.low.comp = false) :
    (ut.lookupOrCreate entry).1.Inv := by
  unfold lookupOrCreate
  cases hf : findEntryAux entry ut.nodes 0 with
  | some _ => exact hut
  | none =>
    have hnotmem : entry ∉ ut.nodes := findEntryAux_none entry ut.nodes 0 hf
    have hget_append : ∀ (id : ℕ) (e : NodeEntry n),
        (ut.nodes ++ [entry])[id]? = some e →
        (id < ut.nodes.length ∧ ut.nodes[id]? = some e) ∨ (id = ut.nodes.length ∧ e = entry) := by
      intro id e h
      by_cases hid : id < ut.nodes.length
      · rw [List.getElem?_append_left hid] at h
        exact Or.inl ⟨hid, h⟩
      · have hge : ut.nodes.length ≤ id := Nat.le_of_not_lt hid
        rw [List.getElem?_append_right hge] at h
        cases hsub : id - ut.nodes.length with
        | zero =>
          simp only [hsub, List.getElem?_cons_zero, Option.some.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩
        | succ m =>
          simp only [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h
          cases h
    refine
      { valid_high := fun id e h ↦ ?_
        valid_low := fun id e h ↦ ?_
        ordered_high := fun id e w ew h ht hw ↦ ?_
        ordered_low := fun id e w ew h ht hw ↦ ?_
        no_redundant := fun id e h ↦ ?_
        no_comp_low := fun id e h ↦ ?_
        nodup := List.nodup_append.mpr ⟨hut.nodup, List.nodup_singleton entry,
          fun a ha b hb ↦ by
            simp only [List.mem_singleton] at hb
            subst hb
            intro heq; subst heq; exact hnotmem ha⟩ }
    · rcases hget_append id e h with ⟨_, h0⟩ | ⟨rfl, rfl⟩
      · exact hut.valid_high id e h0
      · exact hhi_valid
    · rcases hget_append id e h with ⟨_, h0⟩ | ⟨rfl, rfl⟩
      · exact hut.valid_low id e h0
      · exact hlo_valid
    · rcases hget_append id e h with ⟨hid, h0⟩ | ⟨rfl, rfl⟩
      · have hw_lt : w < id := (hut.valid_high id e h0).2 w ht
        rw [List.getElem?_append_left (lt_trans hw_lt hid)] at hw
        exact hut.ordered_high id e w ew h0 ht hw
      · have hw_lt : w < ut.nodes.length := hhi_valid.2 w ht
        rw [List.getElem?_append_left hw_lt] at hw
        exact hhi_ord w ew ht hw
    · rcases hget_append id e h with ⟨hid, h0⟩ | ⟨rfl, rfl⟩
      · have hw_lt : w < id := (hut.valid_low id e h0).2 w ht
        rw [List.getElem?_append_left (lt_trans hw_lt hid)] at hw
        exact hut.ordered_low id e w ew h0 ht hw
      · have hw_lt : w < ut.nodes.length := hlo_valid.2 w ht
        rw [List.getElem?_append_left hw_lt] at hw
        exact hlo_ord w ew ht hw
    · rcases hget_append id e h with ⟨_, h0⟩ | ⟨_, rfl⟩
      · exact hut.no_redundant id e h0
      · exact hred
    · rcases hget_append id e h with ⟨_, h0⟩ | ⟨_, rfl⟩
      · exact hut.no_comp_low id e h0
      · exact hlo_comp

/-- **Literal Algorithm 2 (`alg:make`, `main.tex:150-165`)**: when `is_complemented(e)` holds, the
source pseudocode builds `node(x, t, e)` without complementing `t` and `e` and then returns
`complement(lookup_or_create(v))`. -/
def updateUtableLiteral (ut : UniqueTable n) (x : Fin n) (t e : CEEdge ℕ) :
    UniqueTable n × CEEdge ℕ :=
  if t = e then (ut, e)
  else if e.comp then
    let res := ut.lookupOrCreate ⟨x, t, e⟩
    (res.1, CEEdge.complement ⟨.inl res.2, false⟩)
  else
    let res := ut.lookupOrCreate ⟨x, t, e⟩
    (res.1, ⟨.inl res.2, false⟩)

/-- **Repaired Algorithm 2 (`alg:make`, `main.tex:150-165`)**: when `is_complemented(e)` holds,
complement both child edges `t` and `e` before inserting into the unique table so the `0`-edge
is uncomplemented and `¬ITE(x, ¬t, ¬e) = ITE(x, t, e)` is preserved (Minato 1990). -/
def updateUtable (ut : UniqueTable n) (x : Fin n) (t e : CEEdge ℕ) :
    UniqueTable n × CEEdge ℕ :=
  if t = e then (ut, e)
  else if e.comp then
    let res := ut.lookupOrCreate ⟨x, t.complement, e.complement⟩
    (res.1, CEEdge.complement ⟨.inl res.2, false⟩)
  else
    let res := ut.lookupOrCreate ⟨x, t, e⟩
    (res.1, ⟨.inl res.2, false⟩)

private theorem updateUtableLiteral_empty_zero_one :
    (UniqueTable.empty 1).updateUtableLiteral 0 CEEdge.zero CEEdge.one =
      (⟨[⟨0, CEEdge.zero, CEEdge.one⟩]⟩, CEEdge.complement ⟨.inl 0, false⟩) := by
  simp [updateUtableLiteral, CEEdge.zero_ne_one, lookupOrCreate, empty, findEntryAux]

/-- **Counterexample 1 to literal Algorithm 2 (`main.tex:156-159`)**: on the valid empty unique
table (`n = 1`), `x = 0`, `t = 0`, `e = 1` (`is_complemented(e) = true`), `updateUtableLiteral`
inserts a node whose `0`-edge is complemented, violating Minato's constraint (`main.tex:355`). -/
theorem alg2_literal_minato_counterexample :
    ¬((UniqueTable.empty 1).updateUtableLiteral 0 CEEdge.zero CEEdge.one).1.Inv := by
  rw [updateUtableLiteral_empty_zero_one]
  intro hinv
  have hcomp := hinv.no_comp_low 0 ⟨0, CEEdge.zero, CEEdge.one⟩ rfl
  simp at hcomp

/-- **Counterexample 2 to literal Algorithm 2 (`main.tex:156-159`)**: on `x = 0`, `t = 0`,
`e = 1`, the intended Boolean function is `ITE(x₀, 0, 1) = ¬x₀`, whereas `updateUtableLiteral`
produces a node evaluating to `x₀ ≠ ¬x₀`. -/
theorem alg2_literal_semantics_counterexample :
    ((UniqueTable.empty 1).updateUtableLiteral 0 CEEdge.zero CEEdge.one).1.evalTableRef
        ((UniqueTable.empty 1).updateUtableLiteral 0 CEEdge.zero CEEdge.one).2 ≠
      iteOp (bfVar (0 : Fin 1))
        ((UniqueTable.empty 1).evalTableRef CEEdge.zero)
        ((UniqueTable.empty 1).evalTableRef CEEdge.one) := by
  rw [updateUtableLiteral_empty_zero_one]
  intro h
  have h0 := congrFun h (fun _ ↦ false)
  simp [evalTableRef, evalNodeAux] at h0

private theorem ord_of_lt_refLevel {ut : UniqueTable n} {x : Fin n} {r : CEEdge ℕ}
    (hr : x.val < ut.refLevel r) (w : ℕ) (ew : NodeEntry n)
    (hwt : r.target = .inl w) (hget : ut.nodes[w]? = some ew) : x < ew.var := by
  have hlv : ut.refLevel r = ew.var.val := by simp [refLevel, hwt, hget]
  rw [hlv] at hr
  exact hr

/-- Repaired `updateUtable` preserves `Inv`. -/
theorem updateUtable_inv {ut : UniqueTable n} (hut : ut.Inv) (x : Fin n) (t e : CEEdge ℕ)
    (ht : ValidRef ut.nodes.length t) (he : ValidRef ut.nodes.length e)
    (ht_lv : x.val < ut.refLevel t) (he_lv : x.val < ut.refLevel e) :
    (ut.updateUtable x t e).1.Inv := by
  unfold updateUtable
  split_ifs with hte hcomp
  · exact hut
  · exact lookupOrCreate_inv hut ⟨x, t.complement, e.complement⟩
      ht.complement he.complement
      (ord_of_lt_refLevel (by simpa using ht_lv))
      (ord_of_lt_refLevel (by simpa using he_lv))
      (fun h ↦ hte (CEEdge.complement_injective h)) (by simp [hcomp])
  · exact lookupOrCreate_inv hut ⟨x, t, e⟩ ht he
      (ord_of_lt_refLevel ht_lv) (ord_of_lt_refLevel he_lv)
      hte (Bool.eq_false_iff.mpr hcomp)

/-- Repaired `updateUtable` monotonically extends the unique table. -/
theorem updateUtable_extends (ut : UniqueTable n) (x : Fin n) (t e : CEEdge ℕ) :
    ut.Extends (ut.updateUtable x t e).1 := by
  unfold updateUtable
  split_ifs
  · exact Extends.refl ut
  · exact lookupOrCreate_extends ut _
  · exact lookupOrCreate_extends ut _

/-- Repaired `updateUtable` returns a valid reference in the resulting unique table. -/
theorem updateUtable_validRef {ut : UniqueTable n} (x : Fin n) (t e : CEEdge ℕ)
    (he : ValidRef ut.nodes.length e) :
    ValidRef (ut.updateUtable x t e).1.nodes.length (ut.updateUtable x t e).2 := by
  unfold updateUtable
  split_ifs
  · exact he
  · obtain ⟨hid_lt, _⟩ := lookupOrCreate_getElem ut ⟨x, t.complement, e.complement⟩
    refine ⟨CEEdge.usesOnlyZeroLeaf_complement (CEEdge.usesOnlyZeroLeaf_inl _ _), fun w hw ↦ ?_⟩
    simp only [CEEdge.target_complement] at hw
    cases hw
    exact hid_lt
  · obtain ⟨hid_lt, _⟩ := lookupOrCreate_getElem ut ⟨x, t, e⟩
    refine ⟨CEEdge.usesOnlyZeroLeaf_inl _ _, fun w hw ↦ ?_⟩
    cases hw
    exact hid_lt

/-- **Exact `ITE` semantics of repaired `updateUtable`** (`main.tex:150-168`):
evaluating the returned reference computes `ITE(x, eval t, eval e)`. -/
theorem updateUtable_eval {ut : UniqueTable n} (hut : ut.Inv) (x : Fin n) (t e : CEEdge ℕ)
    (ht : ValidRef ut.nodes.length t) (he : ValidRef ut.nodes.length e)
    (ht_lv : x.val < ut.refLevel t) (he_lv : x.val < ut.refLevel e) :
    (ut.updateUtable x t e).1.evalTableRef (ut.updateUtable x t e).2 =
      iteOp (bfVar x) (ut.evalTableRef t) (ut.evalTableRef e) := by
  unfold updateUtable
  split_ifs with hte hcomp
  · subst hte
    exact (iteOp_same (bfVar x) (ut.evalTableRef t)).symm
  · have hinv' := lookupOrCreate_inv hut ⟨x, t.complement, e.complement⟩
      ht.complement he.complement
      (ord_of_lt_refLevel (by simpa using ht_lv))
      (ord_of_lt_refLevel (by simpa using he_lv))
      (fun h ↦ hte (CEEdge.complement_injective h)) (by simp [hcomp])
    have hext := lookupOrCreate_extends ut ⟨x, t.complement, e.complement⟩
    obtain ⟨_, hget⟩ := lookupOrCreate_getElem ut ⟨x, t.complement, e.complement⟩
    rw [evalTableRef_complement, evalTableRef_inl_eq_iteOp hinv' hget]
    rw [evalTableRef_of_extends hut hext ht.complement,
      evalTableRef_of_extends hut hext he.complement]
    rw [evalTableRef_complement, evalTableRef_complement, bfNot_iteOp_not]
  · have hinv' := lookupOrCreate_inv hut ⟨x, t, e⟩ ht he
      (ord_of_lt_refLevel ht_lv) (ord_of_lt_refLevel he_lv)
      hte (Bool.eq_false_iff.mpr hcomp)
    have hext := lookupOrCreate_extends ut ⟨x, t, e⟩
    obtain ⟨_, hget⟩ := lookupOrCreate_getElem ut ⟨x, t, e⟩
    rw [evalTableRef_inl_eq_iteOp hinv' hget]
    rw [evalTableRef_of_extends hut hext ht, evalTableRef_of_extends hut hext he]

/-- The level of the reference returned by `updateUtable` is at least `x.val`. -/
theorem le_refLevel_updateUtable {ut : UniqueTable n} (x : Fin n) (t e : CEEdge ℕ)
    (he_lv : x.val < ut.refLevel e) :
    x.val ≤ (ut.updateUtable x t e).1.refLevel (ut.updateUtable x t e).2 := by
  unfold updateUtable
  split_ifs
  · exact le_of_lt he_lv
  · obtain ⟨_, hget⟩ := lookupOrCreate_getElem ut ⟨x, t.complement, e.complement⟩
    simp [refLevel, hget]
  · obtain ⟨_, hget⟩ := lookupOrCreate_getElem ut ⟨x, t, e⟩
    simp [refLevel, hget]

end UniqueTable

end Papers.arxiv_2305_00039
