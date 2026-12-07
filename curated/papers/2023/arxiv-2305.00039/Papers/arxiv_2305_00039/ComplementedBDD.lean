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

public import Papers.arxiv_2305_00039.Defs
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Order.Fin.Basic

/-!
# Complemented-Edge BDDs and Minato Canonicity

Formalizes Appendix B.3 (`main.tex:349-356`) of Capogrosso et al., *HermesBDD: A Multi-Core and
Multi-Platform Binary Decision Diagram Package* (`arXiv:2305.00039`).

## Main definitions

- `CEEdge`, `CEEdge.complement`, `CEEdge.zero`, `CEEdge.one`, `CEEdge.UsesOnlyZeroLeaf`:
  complemented BDD edges with constant-time involutive negation (`main.tex:352-355`).
- `CEBDD`, `CEBDD.IsOrdered`, `CEBDD.IsReduced`, `CEBDD.IsMinatoCanonical`, `CEBDD.IsCEROBDD`:
  complemented-edge BDDs enforcing Minato's two canonicity constraints (only `0` as leaf value,
  no complemented `0`-edges; `main.tex:354-355`).
- `RootedCEBDDIso`: rooted isomorphism of complemented-edge BDDs.

## Main results

- `CEBDD.evalEdge_complement`: flipping an edge complement bit negates the represented function.
- `CEBDD.evalEdge_injective_of_isCEROBDD`: distinct Minato-canonical edges compute distinct
  Boolean functions.
- `minato_canonical_iso`: **Minato's Canonicity Theorem** (`main.tex:352-356`): any two
  reachable Minato-canonical CE-ROBDDs computing the same Boolean function are uniquely
  isomorphic.
- `minato_negation_shares_dag`: complementing the root edge represents `¬f` on the exact same
  underlying DAG without allocating new nodes.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-! ### Complemented edges (`main.tex:349-356`) -/

/-- A complemented BDD edge pointing to either an internal vertex (`Sum.inl u`) or a terminal
leaf (`Sum.inr c`), carrying a Boolean complement bit (`comp = true` negates the target
function; `main.tex:352`). -/
@[ext]
structure CEEdge (V : Type*) where
  /-- Target vertex or terminal leaf. -/
  target : V ⊕ Bool
  /-- Complement attribute (`is_complemented`). -/
  comp : Bool
  deriving DecidableEq

namespace CEEdge

variable {V V₁ V₂ : Type*}

/-- Constant-time edge complementation (`main.tex:159, 352`). -/
def complement (e : CEEdge V) : CEEdge V := ⟨e.target, !e.comp⟩

/-- Canonical uncomplemented `0`-leaf (`false`). -/
def zero : CEEdge V := ⟨.inr false, false⟩

/-- Canonical complemented `0`-leaf representing `1` (`true`, Minato constraint 1). -/
def one : CEEdge V := ⟨.inr false, true⟩

/-- Minato's first constraint (`main.tex:354`): only `0` (`false`) is used as a terminal leaf. -/
def UsesOnlyZeroLeaf (e : CEEdge V) : Prop :=
  ∀ c : Bool, e.target = .inr c → c = false

/-- Map the vertex type of a complemented edge while keeping terminals and complement bits. -/
def map (f : V₁ → V₂) (e : CEEdge V₁) : CEEdge V₂ := ⟨Sum.map f id e.target, e.comp⟩

/-- Target of a complemented edge is unchanged by `complement`. -/
@[simp] theorem target_complement (e : CEEdge V) : e.complement.target = e.target := by rfl

/-- Complement bit flips under `complement`. -/
@[simp] theorem comp_complement (e : CEEdge V) : e.complement.comp = !e.comp := by rfl

/-- Target of `zero` is `Sum.inr false`. -/
@[simp] theorem target_zero : (zero : CEEdge V).target = .inr false := by rfl

/-- Complement bit of `zero` is `false`. -/
@[simp] theorem comp_zero : (zero : CEEdge V).comp = false := by rfl

/-- Target of `one` is `Sum.inr false`. -/
@[simp] theorem target_one : (one : CEEdge V).target = .inr false := by rfl

/-- Complement bit of `one` is `true`. -/
@[simp] theorem comp_one : (one : CEEdge V).comp = true := by rfl

/-- `complement` is involutive. -/
@[simp] theorem complement_complement (e : CEEdge V) : e.complement.complement = e := by
  cases e
  simp [complement]

/-- `complement` of `zero` is `one`. -/
@[simp] theorem complement_zero : (zero : CEEdge V).complement = one := by rfl

/-- `complement` of `one` is `zero`. -/
@[simp] theorem complement_one : (one : CEEdge V).complement = zero := by rfl

/-- `complement` is injective. -/
theorem complement_injective : Function.Injective (@complement V) := by
  intro e₁ e₂ h
  simpa using congrArg complement h

/-- `complement` preserves `UsesOnlyZeroLeaf`. -/
theorem usesOnlyZeroLeaf_complement {e : CEEdge V} (h : e.UsesOnlyZeroLeaf) :
    e.complement.UsesOnlyZeroLeaf := h

/-- Replacing the complement bit preserves `UsesOnlyZeroLeaf`. -/
theorem usesOnlyZeroLeaf_withComp {e : CEEdge V} (h : e.UsesOnlyZeroLeaf) (c : Bool) :
    (⟨e.target, c⟩ : CEEdge V).UsesOnlyZeroLeaf := h

/-- `zero` uses only the `0`-leaf. -/
theorem usesOnlyZeroLeaf_zero : (zero : CEEdge V).UsesOnlyZeroLeaf := by
  intro c hc
  cases hc
  rfl

/-- `one` uses only the `0`-leaf. -/
theorem usesOnlyZeroLeaf_one : (one : CEEdge V).UsesOnlyZeroLeaf := by
  intro c hc
  cases hc
  rfl

/-- Characterization of `UsesOnlyZeroLeaf`. -/
theorem usesOnlyZeroLeaf_iff (e : CEEdge V) :
    e.UsesOnlyZeroLeaf ↔ ∀ c : Bool, e.target = .inr c → c = false := by rfl

/-- Every internal-node edge trivially uses only the `0`-leaf. -/
theorem usesOnlyZeroLeaf_inl (u : V) (comp : Bool) :
    (⟨.inl u, comp⟩ : CEEdge V).UsesOnlyZeroLeaf := by
  intro c hc
  cases hc

/-- `zero` and `one` are distinct complemented edges. -/
theorem zero_ne_one : (zero : CEEdge V) ≠ one := by
  intro h
  have hc := congrArg CEEdge.comp h
  simp at hc

/-- Mapping internal vertices preserves `target`. -/
@[simp] theorem target_map (f : V₁ → V₂) (e : CEEdge V₁) :
    (e.map f).target = Sum.map f id e.target := by rfl

/-- Mapping internal vertices preserves `comp`. -/
@[simp] theorem comp_map (f : V₁ → V₂) (e : CEEdge V₁) : (e.map f).comp = e.comp := by rfl

/-- Mapping internal vertices commutes with `complement`. -/
@[simp] theorem map_complement (f : V₁ → V₂) (e : CEEdge V₁) :
    e.complement.map f = (e.map f).complement := by rfl

end CEEdge

/-! ### Complemented-edge BDDs and Minato canonicity (`main.tex:349-356`) -/

/-- A complemented-edge BDD over `n` Boolean variables with internal vertex type `V`. -/
@[ext]
structure CEBDD (n : ℕ) (V : Type*) where
  /-- High (`1`-branch) edge of each internal vertex. -/
  high : V → CEEdge V
  /-- Low (`0`-branch) edge of each internal vertex. -/
  low : V → CEEdge V
  /-- Variable associated to each internal vertex. -/
  var : V → Fin n

namespace CEBDD

variable {n : ℕ} {V V₁ V₂ : Type*}

/-- Ordering invariant for a complemented-edge BDD. -/
structure IsOrdered (b : CEBDD n V) : Prop where
  /-- High child internal vertices have strictly greater variable index. -/
  high_lt : ∀ u w, (b.high u).target = .inl w → b.var u < b.var w
  /-- Low child internal vertices have strictly greater variable index. -/
  low_lt : ∀ u w, (b.low u).target = .inl w → b.var u < b.var w

/-- Reduction invariant for a complemented-edge BDD. -/
structure IsReduced (b : CEBDD n V) : Prop where
  /-- No redundant node with identical high and low edges. -/
  no_redundant : ∀ u : V, b.high u ≠ b.low u
  /-- No duplicate internal nodes sharing `(var, high, low)`. -/
  no_duplicate : ∀ u₁ u₂ : V,
    b.var u₁ = b.var u₂ → b.high u₁ = b.high u₂ → b.low u₁ = b.low u₂ → u₁ = u₂

/-- Minato's two canonicity constraints for complemented-edge BDDs (`main.tex:354-355`). -/
structure IsMinatoCanonical (b : CEBDD n V) : Prop where
  /-- Only `0` is used as a terminal leaf on high edges. -/
  only_zero_leaf_high : ∀ u : V, (b.high u).UsesOnlyZeroLeaf
  /-- Only `0` is used as a terminal leaf on low edges. -/
  only_zero_leaf_low : ∀ u : V, (b.low u).UsesOnlyZeroLeaf
  /-- No complemented edges are allowed on `0`-edges (low edges). -/
  no_comp_low : ∀ u : V, (b.low u).comp = false

/-- A Minato-canonical reduced ordered complemented-edge BDD (CE-ROBDD). -/
structure IsCEROBDD (b : CEBDD n V) : Prop where
  /-- Ordering invariant. -/
  ordered : b.IsOrdered
  /-- Reduction invariant. -/
  reduced : b.IsReduced
  /-- Minato's canonicity constraints. -/
  minato : b.IsMinatoCanonical

/-- Variable level of a complemented edge (`(b.var u).val` for internal targets, `n` for leaves). -/
def edgeLevel (b : CEBDD n V) (e : CEEdge V) : ℕ :=
  match e.target with
  | .inl u => (b.var u).val
  | .inr _ => n

/-- Level of an internal target edge. -/
@[simp] theorem edgeLevel_inl (b : CEBDD n V) (u : V) (c : Bool) :
    b.edgeLevel ⟨.inl u, c⟩ = (b.var u).val := by rfl

/-- Level of a terminal target edge. -/
@[simp] theorem edgeLevel_inr (b : CEBDD n V) (t c : Bool) :
    b.edgeLevel ⟨.inr t, c⟩ = n := by rfl

/-- Flipping the complement bit does not change `edgeLevel`. -/
theorem edgeLevel_mk_comp (b : CEBDD n V) (t : V ⊕ Bool) (c₁ c₂ : Bool) :
    b.edgeLevel ⟨t, c₁⟩ = b.edgeLevel ⟨t, c₂⟩ := by rfl

/-- High child has strictly greater edge level than the parent vertex. -/
theorem edgeLevel_high_gt {b : CEBDD n V} (hb : b.IsOrdered) (u : V) :
    (b.var u).val < b.edgeLevel (b.high u) := by
  unfold edgeLevel
  cases h : (b.high u).target with
  | inr _ => exact (b.var u).isLt
  | inl w => exact hb.high_lt u w h

/-- Low child has strictly greater edge level than the parent vertex. -/
theorem edgeLevel_low_gt {b : CEBDD n V} (hb : b.IsOrdered) (u : V) :
    (b.var u).val < b.edgeLevel (b.low u) := by
  unfold edgeLevel
  cases h : (b.low u).target with
  | inr _ => exact (b.var u).isLt
  | inl w => exact hb.low_lt u w h

/-- Remaining-level bound for the high child of an internal vertex. -/
theorem sub_edgeLevel_high_le {b : CEBDD n V} (hb : b.IsOrdered) (u : V) {k : ℕ}
    (hk : n - (b.var u).val ≤ k + 1) : n - b.edgeLevel (b.high u) ≤ k := by
  have hgt := edgeLevel_high_gt hb u
  have hlt := (b.var u).isLt
  omega

/-- Remaining-level bound for the low child of an internal vertex. -/
theorem sub_edgeLevel_low_le {b : CEBDD n V} (hb : b.IsOrdered) (u : V) {k : ℕ}
    (hk : n - (b.var u).val ≤ k + 1) : n - b.edgeLevel (b.low u) ≤ k := by
  have hgt := edgeLevel_low_gt hb u
  have hlt := (b.var u).isLt
  omega

private def evalEdgeAux (b : CEBDD n V) (a : BitString n) : ℕ → CEEdge V → Bool
  | _, ⟨.inr c, comp⟩ => xor comp c
  | 0, ⟨.inl _, _⟩ => false
  | k + 1, ⟨.inl u, comp⟩ =>
    xor comp (evalEdgeAux b a k (cond (a (b.var u)) (b.high u) (b.low u)))

private theorem evalEdgeAux_inr (b : CEBDD n V) (a : BitString n) (k : ℕ) (c comp : Bool) :
    evalEdgeAux b a k ⟨.inr c, comp⟩ = xor comp c := by
  cases k <;> rfl

private theorem evalEdgeAux_indep {b : CEBDD n V} (hb : b.IsOrdered) (a : BitString n) :
    ∀ (k₁ k₂ : ℕ) (e : CEEdge V),
      n - b.edgeLevel e ≤ k₁ → n - b.edgeLevel e ≤ k₂ →
      evalEdgeAux b a k₁ e = evalEdgeAux b a k₂ e := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ e he₁ _
    rcases e with ⟨t, comp⟩
    cases t with
    | inr c => simp [evalEdgeAux_inr]
    | inl u =>
      have hlt := (b.var u).isLt
      rw [edgeLevel_inl] at he₁
      omega
  | succ k₁ ih =>
    intro k₂ e he₁ he₂
    rcases e with ⟨t, comp⟩
    cases t with
    | inr c => simp [evalEdgeAux_inr]
    | inl u =>
      cases k₂ with
      | zero =>
        have hlt := (b.var u).isLt
        rw [edgeLevel_inl] at he₂
        omega
      | succ k₂ =>
        simp only [evalEdgeAux]
        congr 1
        rw [edgeLevel_inl] at he₁ he₂
        cases a (b.var u)
        · exact ih k₂ _ (sub_edgeLevel_low_le hb u he₁) (sub_edgeLevel_low_le hb u he₂)
        · exact ih k₂ _ (sub_edgeLevel_high_le hb u he₁) (sub_edgeLevel_high_le hb u he₂)

/-- Evaluate a complemented edge of an ordered `CEBDD` on assignment `a : BitString n`. -/
def evalEdge (b : CEBDD n V) (_hb : b.IsOrdered) (e : CEEdge V) : BooleanFunction n :=
  fun a ↦ evalEdgeAux b a n e

/-- Evaluate an uncomplemented internal vertex of an ordered `CEBDD`. -/
def evalNode (b : CEBDD n V) (hb : b.IsOrdered) (u : V) : BooleanFunction n :=
  b.evalEdge hb ⟨.inl u, false⟩

/-- Evaluating a terminal edge XORs the leaf value with the complement bit. -/
@[simp] theorem evalEdge_inr {b : CEBDD n V} (hb : b.IsOrdered) (c comp : Bool)
    (a : BitString n) : b.evalEdge hb ⟨.inr c, comp⟩ a = xor comp c := by
  unfold evalEdge
  exact evalEdgeAux_inr b a n c comp

/-- Evaluating `CEEdge.zero` yields the constant `0` function. -/
@[simp] theorem evalEdge_zero {b : CEBDD n V} (hb : b.IsOrdered) :
    b.evalEdge hb CEEdge.zero = bfFalse n := by
  funext a
  rw [bfFalse_eval]
  exact evalEdge_inr hb false false a

/-- Evaluating `CEEdge.one` yields the constant `1` function. -/
@[simp] theorem evalEdge_one {b : CEBDD n V} (hb : b.IsOrdered) :
    b.evalEdge hb CEEdge.one = bfTrue n := by
  funext a
  rw [bfTrue_eval]
  exact evalEdge_inr hb false true a

/-- Evaluating an internal edge branches on `b.var u` and XORs the complement bit. -/
theorem evalEdge_inl {b : CEBDD n V} (hb : b.IsOrdered) (u : V) (comp : Bool)
    (a : BitString n) :
    b.evalEdge hb ⟨.inl u, comp⟩ a =
      xor comp (cond (a (b.var u)) (b.evalEdge hb (b.high u) a) (b.evalEdge hb (b.low u) a)) := by
  unfold evalEdge
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (b.var u).isLt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [evalEdgeAux]
  congr 1
  cases hbit : a (b.var u)
  · simp only [Bool.cond_false]
    exact evalEdgeAux_indep hb a m (m + 1) (b.low u)
      (sub_edgeLevel_low_le hb u (Nat.sub_le _ _)) (Nat.sub_le _ _)
  · simp only [Bool.cond_true]
    exact evalEdgeAux_indep hb a m (m + 1) (b.high u)
      (sub_edgeLevel_high_le hb u (Nat.sub_le _ _)) (Nat.sub_le _ _)

/-- **Constant-time edge complementation semantics** (`main.tex:352`): complementing an edge
negates the represented Boolean function. -/
theorem evalEdge_complement {b : CEBDD n V} (hb : b.IsOrdered) (e : CEEdge V) :
    b.evalEdge hb e.complement = bfNot (b.evalEdge hb e) := by
  funext a
  rcases e with ⟨t, comp⟩
  cases t with
  | inr c =>
    simp only [CEEdge.complement, evalEdge_inr, bfNot_eval]
    cases comp <;> cases c <;> rfl
  | inl u =>
    simp only [CEEdge.complement, bfNot_eval]
    rw [evalEdge_inl hb u (!comp) a, evalEdge_inl hb u comp a]
    cases comp <;> cases cond (a (b.var u)) _ _ <;> rfl

/-- Applying an explicit outer complement bit `c` to an edge shifts its complement flag by `xor`. -/
theorem evalEdge_xor_comp {b : CEBDD n V} (hb : b.IsOrdered) (e : CEEdge V) (c : Bool)
    (a : BitString n) :
    b.evalEdge hb ⟨e.target, xor c e.comp⟩ a = xor c (b.evalEdge hb e a) := by
  cases c
  · simp only [Bool.false_xor]
  · have h : (⟨e.target, xor true e.comp⟩ : CEEdge V) = e.complement := by
      cases e; simp [CEEdge.complement]
    rw [h, evalEdge_complement hb e, bfNot_eval]
    cases b.evalEdge hb e a <;> rfl

/-- An ordered complemented-edge BDD edge does not depend on any variable preceding its level. -/
theorem not_dependsOn_evalEdge_of_lt {b : CEBDD n V} (hb : b.IsOrdered) (e : CEEdge V)
    {i : Fin n} (hi : i.val < b.edgeLevel e) :
    ¬DependsOn (b.evalEdge hb e) i := by
  suffices ∀ (k : ℕ) (e' : CEEdge V), n - b.edgeLevel e' ≤ k → i.val < b.edgeLevel e' →
      ¬DependsOn (b.evalEdge hb e') i from
    this n e (Nat.sub_le _ _) hi
  intro k
  induction k with
  | zero =>
    intro e' he' _
    rcases e' with ⟨t, comp⟩
    cases t with
    | inr c =>
      rw [not_dependsOn_iff]
      funext a
      simp
    | inl u =>
      have hlt := (b.var u).isLt
      rw [edgeLevel_inl] at he'
      omega
  | succ k ih =>
    intro e' he' hie'
    rcases e' with ⟨t, comp⟩
    cases t with
    | inr c =>
      rw [not_dependsOn_iff]
      funext a
      simp
    | inl u =>
      rw [not_dependsOn_iff]
      rw [edgeLevel_inl] at he' hie'
      have hne : b.var u ≠ i := fun heq ↦ by omega
      have hhi := (not_dependsOn_iff _ _).mp
        (ih (b.high u) (sub_edgeLevel_high_le hb u he') (lt_trans hie' (edgeLevel_high_gt hb u)))
      have hlo := (not_dependsOn_iff _ _).mp
        (ih (b.low u) (sub_edgeLevel_low_le hb u he') (lt_trans hie' (edgeLevel_low_gt hb u)))
      funext a
      simp only [cofactor_eval, evalEdge_inl hb u comp, Function.update_of_ne hne]
      cases a (b.var u)
      · have hval := congrFun hlo a
        simp only [cofactor_eval] at hval
        simp [hval]
      · have hval := congrFun hhi a
        simp only [cofactor_eval] at hval
        simp [hval]

/-- Positive cofactor of an internal edge at its own variable. -/
theorem cofactor_evalEdge_inl_true {b : CEBDD n V} (hb : b.IsOrdered) (u : V) (comp : Bool) :
    cofactor (b.evalEdge hb ⟨.inl u, comp⟩) (b.var u) true =
      b.evalEdge hb ⟨(b.high u).target, xor comp (b.high u).comp⟩ := by
  have hnd := not_dependsOn_evalEdge_of_lt hb (b.high u) (edgeLevel_high_gt hb u)
  funext a
  simp only [cofactor_eval, evalEdge_inl hb u comp, Function.update_self, Bool.cond_true]
  rw [evalEdge_xor_comp hb (b.high u) comp a]
  congr 1
  simpa only [cofactor_eval] using congrFun (cofactor_eq_self_of_not_dependsOn hnd true) a

/-- Negative cofactor of an internal edge at its own variable. -/
theorem cofactor_evalEdge_inl_false {b : CEBDD n V} (hb : b.IsOrdered) (u : V) (comp : Bool) :
    cofactor (b.evalEdge hb ⟨.inl u, comp⟩) (b.var u) false =
      b.evalEdge hb ⟨(b.low u).target, xor comp (b.low u).comp⟩ := by
  have hnd := not_dependsOn_evalEdge_of_lt hb (b.low u) (edgeLevel_low_gt hb u)
  funext a
  simp only [cofactor_eval, evalEdge_inl hb u comp, Function.update_self, Bool.cond_false]
  rw [evalEdge_xor_comp hb (b.low u) comp a]
  congr 1
  simpa only [cofactor_eval] using congrFun (cofactor_eq_self_of_not_dependsOn hnd false) a

private theorem edge_eq_of_xor_eq {e₁ e₂ : CEEdge V} {c : Bool}
    (h : (⟨e₁.target, xor c e₁.comp⟩ : CEEdge V) = ⟨e₂.target, xor c e₂.comp⟩) : e₁ = e₂ := by
  rcases e₁ with ⟨t₁, c₁⟩
  rcases e₂ with ⟨t₂, c₂⟩
  simp only [CEEdge.mk.injEq] at h
  rcases h with ⟨rfl, hc⟩
  cases c <;> cases c₁ <;> cases c₂ <;> simp_all

/-- **Injectivity of edge evaluation in a Minato-canonical CE-ROBDD** (`main.tex:352-356`):
any two edges using only the `0`-leaf represent the same Boolean function iff they are identical. -/
theorem evalEdge_injective_of_isCEROBDD {b : CEBDD n V} (hb : b.IsCEROBDD)
    {e₁ e₂ : CEEdge V} (hz₁ : e₁.UsesOnlyZeroLeaf) (hz₂ : e₂.UsesOnlyZeroLeaf)
    (heq : b.evalEdge hb.ordered e₁ = b.evalEdge hb.ordered e₂) : e₁ = e₂ := by
  suffices ∀ (k : ℕ) (x y : CEEdge V),
      n - b.edgeLevel x ≤ k → n - b.edgeLevel y ≤ k →
      x.UsesOnlyZeroLeaf → y.UsesOnlyZeroLeaf →
      b.evalEdge hb.ordered x = b.evalEdge hb.ordered y → x = y from
    this n e₁ e₂ (Nat.sub_le _ _) (Nat.sub_le _ _) hz₁ hz₂ heq
  intro k
  induction k with
  | zero =>
    intro x y hx hy hzx hzy hxy
    rcases x with ⟨tx, cx⟩
    rcases y with ⟨ty, cy⟩
    cases tx with
    | inl u =>
      have hlt := (b.var u).isLt
      rw [edgeLevel_inl] at hx
      omega
    | inr lx =>
      cases ty with
      | inl v =>
        have hlt := (b.var v).isLt
        rw [edgeLevel_inl] at hy
        omega
      | inr ly =>
        have hlx : lx = false := hzx lx rfl
        have hly : ly = false := hzy ly rfl
        subst hlx; subst hly
        have hval := congrFun hxy (fun _ ↦ false)
        simp only [evalEdge_inr] at hval
        cases cx <;> cases cy <;> simp_all
  | succ k ih =>
    intro x y hx hy hzx hzy hxy
    rcases x with ⟨tx, cx⟩
    rcases y with ⟨ty, cy⟩
    cases tx with
    | inr lx =>
      cases ty with
      | inr ly =>
        have hlx : lx = false := hzx lx rfl
        have hly : ly = false := hzy ly rfl
        subst hlx; subst hly
        have hval := congrFun hxy (fun _ ↦ false)
        simp only [evalEdge_inr] at hval
        cases cx <;> cases cy <;> simp_all
      | inl v =>
        rw [edgeLevel_inl] at hy
        have hc : b.evalEdge hb.ordered ⟨(b.high v).target, xor cy (b.high v).comp⟩ =
            b.evalEdge hb.ordered ⟨(b.low v).target, xor cy (b.low v).comp⟩ := by
          rw [← cofactor_evalEdge_inl_true hb.ordered v cy,
            ← cofactor_evalEdge_inl_false hb.ordered v cy, ← hxy]
          funext a
          simp
        have hchild := ih
          ⟨(b.high v).target, xor cy (b.high v).comp⟩
          ⟨(b.low v).target, xor cy (b.low v).comp⟩
          (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered v hy)
          (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered v hy)
          (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high v) _)
          (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low v) _) hc
        exact absurd (edge_eq_of_xor_eq hchild) (hb.reduced.no_redundant v)
    | inl u =>
      cases ty with
      | inr ly =>
        rw [edgeLevel_inl] at hx
        have hc : b.evalEdge hb.ordered ⟨(b.high u).target, xor cx (b.high u).comp⟩ =
            b.evalEdge hb.ordered ⟨(b.low u).target, xor cx (b.low u).comp⟩ := by
          rw [← cofactor_evalEdge_inl_true hb.ordered u cx,
            ← cofactor_evalEdge_inl_false hb.ordered u cx, hxy]
          funext a
          simp
        have hchild := ih
          ⟨(b.high u).target, xor cx (b.high u).comp⟩
          ⟨(b.low u).target, xor cx (b.low u).comp⟩
          (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered u hx)
          (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered u hx)
          (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high u) _)
          (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low u) _) hc
        exact absurd (edge_eq_of_xor_eq hchild) (hb.reduced.no_redundant u)
      | inl v =>
        rw [edgeLevel_inl] at hx hy
        rcases lt_trichotomy (b.var u) (b.var v) with hlt | hvar | hgt
        · have hnd := not_dependsOn_evalEdge_of_lt hb.ordered ⟨.inl v, cy⟩ (i := b.var u) hlt
          rw [← hxy, not_dependsOn_iff, cofactor_evalEdge_inl_true,
            cofactor_evalEdge_inl_false] at hnd
          have hchild := ih
            ⟨(b.high u).target, xor cx (b.high u).comp⟩
            ⟨(b.low u).target, xor cx (b.low u).comp⟩
            (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered u hx)
            (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered u hx)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high u) _)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low u) _) hnd
          exact absurd (edge_eq_of_xor_eq hchild) (hb.reduced.no_redundant u)
        · have hlo_eq : b.evalEdge hb.ordered ⟨(b.low u).target, xor cx (b.low u).comp⟩ =
              b.evalEdge hb.ordered ⟨(b.low v).target, xor cy (b.low v).comp⟩ := by
            rw [← cofactor_evalEdge_inl_false hb.ordered u cx, hxy, hvar,
              cofactor_evalEdge_inl_false hb.ordered v cy]
          have hlo_edge := ih
            ⟨(b.low u).target, xor cx (b.low u).comp⟩
            ⟨(b.low v).target, xor cy (b.low v).comp⟩
            (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered u hx)
            (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered v hy)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low u) _)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low v) _) hlo_eq
          have hcl_u := hb.minato.no_comp_low u
          have hcl_v := hb.minato.no_comp_low v
          have hcomp : cx = cy := by
            have hcp := congrArg CEEdge.comp hlo_edge
            simpa [hcl_u, hcl_v] using hcp
          subst hcomp
          have hlo : b.low u = b.low v := edge_eq_of_xor_eq hlo_edge
          have hhi_eq : b.evalEdge hb.ordered ⟨(b.high u).target, xor cx (b.high u).comp⟩ =
              b.evalEdge hb.ordered ⟨(b.high v).target, xor cx (b.high v).comp⟩ := by
            rw [← cofactor_evalEdge_inl_true hb.ordered u cx, hxy, hvar,
              cofactor_evalEdge_inl_true hb.ordered v cx]
          have hhi_edge := ih
            ⟨(b.high u).target, xor cx (b.high u).comp⟩
            ⟨(b.high v).target, xor cx (b.high v).comp⟩
            (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered u hx)
            (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered v hy)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high u) _)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high v) _) hhi_eq
          have hhi : b.high u = b.high v := edge_eq_of_xor_eq hhi_edge
          have huv := hb.reduced.no_duplicate u v hvar hhi hlo
          subst huv
          rfl
        · have hnd := not_dependsOn_evalEdge_of_lt hb.ordered ⟨.inl u, cx⟩ (i := b.var v) hgt
          rw [hxy, not_dependsOn_iff, cofactor_evalEdge_inl_true,
            cofactor_evalEdge_inl_false] at hnd
          have hchild := ih
            ⟨(b.high v).target, xor cy (b.high v).comp⟩
            ⟨(b.low v).target, xor cy (b.low v).comp⟩
            (by simpa [edgeLevel] using sub_edgeLevel_high_le hb.ordered v hy)
            (by simpa [edgeLevel] using sub_edgeLevel_low_le hb.ordered v hy)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high v) _)
            (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low v) _) hnd
          exact absurd (edge_eq_of_xor_eq hchild) (hb.reduced.no_redundant v)

/-- Every internal vertex of a Minato-canonical CE-ROBDD depends on its label variable. -/
theorem dependsOn_var_of_isCEROBDD {b : CEBDD n V} (hb : b.IsCEROBDD) (u : V) (c : Bool) :
    DependsOn (b.evalEdge hb.ordered ⟨.inl u, c⟩) (b.var u) := by
  by_contra hnd
  rw [not_dependsOn_iff, cofactor_evalEdge_inl_true, cofactor_evalEdge_inl_false] at hnd
  have heq := evalEdge_injective_of_isCEROBDD hb
    (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_high u) _)
    (CEEdge.usesOnlyZeroLeaf_withComp (hb.minato.only_zero_leaf_low u) _) hnd
  exact hb.reduced.no_redundant u (edge_eq_of_xor_eq heq)

/-- Reachability of targets from a root edge in a complemented-edge BDD. -/
inductive Reachable (b : CEBDD n V) : V ⊕ Bool → V ⊕ Bool → Prop
  /-- Every target is reachable from itself. -/
  | refl (x : V ⊕ Bool) : Reachable b x x
  /-- Step along the high edge of an internal vertex. -/
  | stepHigh {x y : V ⊕ Bool} {u : V} :
      Reachable b x (.inl u) → (b.high u).target = y → Reachable b x y
  /-- Step along the low edge of an internal vertex. -/
  | stepLow {x y : V ⊕ Bool} {u : V} :
      Reachable b x (.inl u) → (b.low u).target = y → Reachable b x y

/-- Every internal vertex of `b` is reachable from the target of root edge `r`. -/
def AllReachableFrom (b : CEBDD n V) (r : CEEdge V) : Prop :=
  ∀ u : V, b.Reachable r.target (.inl u)

private theorem cerobdd_match_edge {b₁ : CEBDD n V₁} {b₂ : CEBDD n V₂}
    (hb₁ : b₁.IsCEROBDD) (hb₂ : b₂.IsCEROBDD) {e₁ : CEEdge V₁} {e₂ : CEEdge V₂}
    (hz₁ : e₁.UsesOnlyZeroLeaf) (hz₂ : e₂.UsesOnlyZeroLeaf)
    (heq : b₁.evalEdge hb₁.ordered e₁ = b₂.evalEdge hb₂.ordered e₂) :
    (e₁.target = .inr false ∧ e₂.target = .inr false ∧ e₁.comp = e₂.comp) ∨
      ∃ u₁ u₂, e₁.target = .inl u₁ ∧ e₂.target = .inl u₂ ∧ b₁.var u₁ = b₂.var u₂ ∧
        b₁.evalEdge hb₁.ordered ⟨(b₁.high u₁).target, xor e₁.comp (b₁.high u₁).comp⟩ =
          b₂.evalEdge hb₂.ordered ⟨(b₂.high u₂).target, xor e₂.comp (b₂.high u₂).comp⟩ ∧
        b₁.evalEdge hb₁.ordered ⟨(b₁.low u₁).target, xor e₁.comp (b₁.low u₁).comp⟩ =
          b₂.evalEdge hb₂.ordered ⟨(b₂.low u₂).target, xor e₂.comp (b₂.low u₂).comp⟩ := by
  rcases e₁ with ⟨t₁, c₁⟩
  rcases e₂ with ⟨t₂, c₂⟩
  cases t₁ with
  | inr l₁ =>
    cases t₂ with
    | inr l₂ =>
      have hl₁ : l₁ = false := hz₁ l₁ rfl
      have hl₂ : l₂ = false := hz₂ l₂ rfl
      subst hl₁; subst hl₂
      have hval := congrFun heq (fun _ ↦ false)
      simp only [evalEdge_inr] at hval
      exact Or.inl ⟨rfl, rfl, by cases c₁ <;> cases c₂ <;> simp_all⟩
    | inl v =>
      have hdep := dependsOn_var_of_isCEROBDD hb₂ v c₂
      rw [← heq] at hdep
      have hnd : ¬DependsOn (b₁.evalEdge hb₁.ordered ⟨.inr l₁, c₁⟩) (b₂.var v) := by
        rw [not_dependsOn_iff]
        funext a
        simp
      exact absurd hdep hnd
  | inl u =>
    cases t₂ with
    | inr l₂ =>
      have hdep := dependsOn_var_of_isCEROBDD hb₁ u c₁
      rw [heq] at hdep
      have hnd : ¬DependsOn (b₂.evalEdge hb₂.ordered ⟨.inr l₂, c₂⟩) (b₁.var u) := by
        rw [not_dependsOn_iff]
        funext a
        simp
      exact absurd hdep hnd
    | inl v =>
      have hvar : b₁.var u = b₂.var v := by
        rcases lt_trichotomy (b₁.var u) (b₂.var v) with hlt | hveq | hgt
        · have hnd := not_dependsOn_evalEdge_of_lt hb₂.ordered ⟨.inl v, c₂⟩ (i := b₁.var u) hlt
          rw [← heq] at hnd
          exact absurd (dependsOn_var_of_isCEROBDD hb₁ u c₁) hnd
        · exact hveq
        · have hnd := not_dependsOn_evalEdge_of_lt hb₁.ordered ⟨.inl u, c₁⟩ (i := b₂.var v) hgt
          rw [heq] at hnd
          exact absurd (dependsOn_var_of_isCEROBDD hb₂ v c₂) hnd
      refine Or.inr ⟨u, v, rfl, rfl, hvar, ?_, ?_⟩
      · rw [← cofactor_evalEdge_inl_true hb₁.ordered u c₁, heq, hvar,
          cofactor_evalEdge_inl_true hb₂.ordered v c₂]
      · rw [← cofactor_evalEdge_inl_false hb₁.ordered u c₁, heq, hvar,
          cofactor_evalEdge_inl_false hb₂.ordered v c₂]

private theorem cerobdd_match_comp_eq {b₁ : CEBDD n V₁} {b₂ : CEBDD n V₂}
    (hb₁ : b₁.IsCEROBDD) (hb₂ : b₂.IsCEROBDD) :
    ∀ (k : ℕ) (e₁ : CEEdge V₁) (e₂ : CEEdge V₂),
      n - b₁.edgeLevel e₁ ≤ k → e₁.UsesOnlyZeroLeaf → e₂.UsesOnlyZeroLeaf →
      b₁.evalEdge hb₁.ordered e₁ = b₂.evalEdge hb₂.ordered e₂ → e₁.comp = e₂.comp := by
  intro k
  induction k with
  | zero =>
    intro e₁ e₂ hk hz₁ hz₂ heq
    rcases cerobdd_match_edge hb₁ hb₂ hz₁ hz₂ heq with
      ⟨_, _, hcomp⟩ | ⟨u₁, _, ht₁, _, _, _, _⟩
    · exact hcomp
    · have hlt := (b₁.var u₁).isLt
      have hl : b₁.edgeLevel e₁ = (b₁.var u₁).val := by simp [edgeLevel, ht₁]
      omega
  | succ k ih =>
    intro e₁ e₂ hk hz₁ hz₂ heq
    rcases cerobdd_match_edge hb₁ hb₂ hz₁ hz₂ heq with
      ⟨_, _, hcomp⟩ | ⟨u₁, u₂, ht₁, ht₂, _, _, hlo⟩
    · exact hcomp
    · have hl : b₁.edgeLevel e₁ = (b₁.var u₁).val := by simp [edgeLevel, ht₁]
      rw [hl] at hk
      have hrec := ih ⟨(b₁.low u₁).target, xor e₁.comp (b₁.low u₁).comp⟩
        ⟨(b₂.low u₂).target, xor e₂.comp (b₂.low u₂).comp⟩
        (by simpa [edgeLevel] using sub_edgeLevel_low_le hb₁.ordered u₁ hk)
        (CEEdge.usesOnlyZeroLeaf_withComp (hb₁.minato.only_zero_leaf_low u₁) _)
        (CEEdge.usesOnlyZeroLeaf_withComp (hb₂.minato.only_zero_leaf_low u₂) _) hlo
      have hcl₁ := hb₁.minato.no_comp_low u₁
      have hcl₂ := hb₂.minato.no_comp_low u₂
      simpa [hcl₁, hcl₂] using hrec

private theorem evalEdge_uncomp_eq_of_eq {b₁ : CEBDD n V₁} {b₂ : CEBDD n V₂}
    (hb₁ : b₁.IsOrdered) (hb₂ : b₂.IsOrdered) {e₁ : CEEdge V₁} {e₂ : CEEdge V₂}
    (hcomp : e₁.comp = e₂.comp)
    (heq : b₁.evalEdge hb₁ e₁ = b₂.evalEdge hb₂ e₂) :
    b₁.evalEdge hb₁ ⟨e₁.target, false⟩ = b₂.evalEdge hb₂ ⟨e₂.target, false⟩ := by
  rcases e₁ with ⟨t₁, c₁⟩
  rcases e₂ with ⟨t₂, c₂⟩
  simp only at hcomp
  subst hcomp
  cases c₁
  · exact heq
  · have h1 : b₁.evalEdge hb₁ ⟨t₁, false⟩ = bfNot (b₁.evalEdge hb₁ ⟨t₁, true⟩) := by
      have : (⟨t₁, false⟩ : CEEdge V₁) = (⟨t₁, true⟩ : CEEdge V₁).complement := rfl
      rw [this, evalEdge_complement]
    have h2 : b₂.evalEdge hb₂ ⟨t₂, false⟩ = bfNot (b₂.evalEdge hb₂ ⟨t₂, true⟩) := by
      have : (⟨t₂, false⟩ : CEEdge V₂) = (⟨t₂, true⟩ : CEEdge V₂).complement := rfl
      rw [this, evalEdge_complement]
    rw [h1, h2, heq]

private theorem exists_match_of_ce_reachable {b₁ : CEBDD n V₁} {b₂ : CEBDD n V₂}
    (hb₁ : b₁.IsCEROBDD) (hb₂ : b₂.IsCEROBDD) {r₁ : CEEdge V₁} {r₂ : CEEdge V₂}
    (hz₁ : r₁.UsesOnlyZeroLeaf) (hz₂ : r₂.UsesOnlyZeroLeaf)
    (hr : b₁.evalEdge hb₁.ordered r₁ = b₂.evalEdge hb₂.ordered r₂)
    {y₁ : V₁ ⊕ Bool} (hreach : b₁.Reachable r₁.target y₁) :
    ∃ y₂ : V₂ ⊕ Bool, b₂.Reachable r₂.target y₂ ∧
      (⟨y₁, false⟩ : CEEdge V₁).UsesOnlyZeroLeaf ∧
      (⟨y₂, false⟩ : CEEdge V₂).UsesOnlyZeroLeaf ∧
      b₁.evalEdge hb₁.ordered ⟨y₁, false⟩ = b₂.evalEdge hb₂.ordered ⟨y₂, false⟩ := by
  have hrcomp : r₁.comp = r₂.comp :=
    cerobdd_match_comp_eq hb₁ hb₂ n r₁ r₂ (Nat.sub_le _ _) hz₁ hz₂ hr
  have hr_uncomp := evalEdge_uncomp_eq_of_eq hb₁.ordered hb₂.ordered hrcomp hr
  induction hreach with
  | refl => exact ⟨r₂.target, .refl _, CEEdge.usesOnlyZeroLeaf_withComp hz₁ false,
      CEEdge.usesOnlyZeroLeaf_withComp hz₂ false, hr_uncomp⟩
  | @stepHigh y' u₁ _ hhi ih =>
    rcases ih with ⟨y₂, hy₂, hzy₁, hzy₂, heq⟩
    rcases cerobdd_match_edge hb₁ hb₂ hzy₁ hzy₂ heq with
      ⟨hcontra, _, _⟩ | ⟨_, u₂, hu₁, rfl, _, hhi_eq, _⟩
    · cases hcontra
    · cases hu₁
      simp only [Bool.false_xor] at hhi_eq
      have hcomp := cerobdd_match_comp_eq hb₁ hb₂ n (b₁.high u₁) (b₂.high u₂) (Nat.sub_le _ _)
        (hb₁.minato.only_zero_leaf_high u₁) (hb₂.minato.only_zero_leaf_high u₂) hhi_eq
      have huncomp := evalEdge_uncomp_eq_of_eq hb₁.ordered hb₂.ordered hcomp hhi_eq
      refine ⟨(b₂.high u₂).target, .stepHigh hy₂ rfl,
        fun c hc ↦ hb₁.minato.only_zero_leaf_high u₁ c (hhi.trans hc),
        CEEdge.usesOnlyZeroLeaf_withComp (hb₂.minato.only_zero_leaf_high u₂) false, ?_⟩
      rw [← hhi]
      exact huncomp
  | @stepLow y' u₁ _ hlo ih =>
    rcases ih with ⟨y₂, hy₂, hzy₁, hzy₂, heq⟩
    rcases cerobdd_match_edge hb₁ hb₂ hzy₁ hzy₂ heq with
      ⟨hcontra, _, _⟩ | ⟨_, u₂, hu₁, rfl, _, _, hlo_eq⟩
    · cases hcontra
    · cases hu₁
      have hcl₁ := hb₁.minato.no_comp_low u₁
      have hcl₂ := hb₂.minato.no_comp_low u₂
      refine ⟨(b₂.low u₂).target, .stepLow hy₂ rfl,
        fun c hc ↦ hb₁.minato.only_zero_leaf_low u₁ c (hlo.trans hc),
        CEEdge.usesOnlyZeroLeaf_withComp (hb₂.minato.only_zero_leaf_low u₂) false, ?_⟩
      rw [← hlo]
      simpa [hcl₁, hcl₂] using hlo_eq

end CEBDD

/-- A rooted isomorphism between two complemented-edge BDDs `(b₁, r₁)` and `(b₂, r₂)`. -/
@[ext]
structure RootedCEBDDIso {n : ℕ} {V₁ V₂ : Type*} (b₁ : CEBDD n V₁) (r₁ : CEEdge V₁)
    (b₂ : CEBDD n V₂) (r₂ : CEEdge V₂) where
  /-- Bijection between internal vertex sets. -/
  vertexEquiv : V₁ ≃ V₂
  /-- Variable labels are preserved. -/
  map_var : ∀ u : V₁, b₂.var (vertexEquiv u) = b₁.var u
  /-- High edges (including complement bits) are preserved. -/
  map_high : ∀ u : V₁, b₂.high (vertexEquiv u) = (b₁.high u).map vertexEquiv
  /-- Low edges (including complement bits) are preserved. -/
  map_low : ∀ u : V₁, b₂.low (vertexEquiv u) = (b₁.low u).map vertexEquiv
  /-- Root edges (including complement bit) correspond under the vertex bijection. -/
  map_root : r₁.map vertexEquiv = r₂

/-- Every rooted CE-BDD isomorphism preserves edge evaluation. -/
theorem RootedCEBDDIso.evalEdge_map {n : ℕ} {V₁ V₂ : Type*}
    {b₁ : CEBDD n V₁} {r₁ : CEEdge V₁} {b₂ : CEBDD n V₂} {r₂ : CEEdge V₂}
    (hb₁ : b₁.IsOrdered) (hb₂ : b₂.IsOrdered) (e : RootedCEBDDIso b₁ r₁ b₂ r₂)
    (x : CEEdge V₁) :
    b₂.evalEdge hb₂ (x.map e.vertexEquiv) = b₁.evalEdge hb₁ x := by
  suffices ∀ (k : ℕ) (y : CEEdge V₁), n - b₁.edgeLevel y ≤ k →
      b₂.evalEdge hb₂ (y.map e.vertexEquiv) = b₁.evalEdge hb₁ y from
    this n x (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy
    rcases y with ⟨t, comp⟩
    cases t with
    | inr c =>
      funext a
      simp [CEEdge.map]
    | inl u =>
      have hlt := (b₁.var u).isLt
      rw [CEBDD.edgeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy
    rcases y with ⟨t, comp⟩
    cases t with
    | inr c =>
      funext a
      simp [CEEdge.map]
    | inl u =>
      funext a
      rw [CEBDD.edgeLevel_inl] at hy
      simp only [CEEdge.map, Sum.map_inl]
      rw [CEBDD.evalEdge_inl hb₂, CEBDD.evalEdge_inl hb₁, e.map_var u, e.map_high u, e.map_low u]
      have hhi := congrFun (ih (b₁.high u) (CEBDD.sub_edgeLevel_high_le hb₁ u hy)) a
      have hlo := congrFun (ih (b₁.low u) (CEBDD.sub_edgeLevel_low_le hb₁ u hy)) a
      cases a (b₁.var u)
      · simp [hlo]
      · simp [hhi]

/-- **Minato's Canonicity Theorem** (`main.tex:352-356`): two reachable Minato-canonical
complemented-edge ROBDDs computing the same Boolean function are uniquely rooted-isomorphic. -/
theorem minato_canonical_iso {n : ℕ} {V₁ V₂ : Type*}
    {b₁ : CEBDD n V₁} {r₁ : CEEdge V₁} {b₂ : CEBDD n V₂} {r₂ : CEEdge V₂}
    (hb₁ : b₁.IsCEROBDD) (hb₂ : b₂.IsCEROBDD)
    (hz₁ : r₁.UsesOnlyZeroLeaf) (hz₂ : r₂.UsesOnlyZeroLeaf)
    (hreach₁ : b₁.AllReachableFrom r₁) (hreach₂ : b₂.AllReachableFrom r₂)
    (heq : b₁.evalEdge hb₁.ordered r₁ = b₂.evalEdge hb₂.ordered r₂) :
    ∃ e : RootedCEBDDIso b₁ r₁ b₂ r₂, ∀ e' : RootedCEBDDIso b₁ r₁ b₂ r₂, e' = e := by
  classical
  have hfwd : ∀ u₁ : V₁, ∃ u₂ : V₂,
      b₁.evalEdge hb₁.ordered ⟨.inl u₁, false⟩ = b₂.evalEdge hb₂.ordered ⟨.inl u₂, false⟩ := by
    intro u₁
    obtain ⟨y₂, _, hzy₁, hzy₂, hy₂⟩ :=
      CEBDD.exists_match_of_ce_reachable hb₁ hb₂ hz₁ hz₂ heq (hreach₁ u₁)
    rcases CEBDD.cerobdd_match_edge hb₁ hb₂ hzy₁ hzy₂ hy₂ with
      ⟨hcontra, _, _⟩ | ⟨_, u₂, hu₁, rfl, _, _, _⟩
    · cases hcontra
    · cases hu₁
      exact ⟨u₂, hy₂⟩
  have hbwd : ∀ u₂ : V₂, ∃ u₁ : V₁,
      b₂.evalEdge hb₂.ordered ⟨.inl u₂, false⟩ = b₁.evalEdge hb₁.ordered ⟨.inl u₁, false⟩ := by
    intro u₂
    obtain ⟨y₁, _, hzy₂, hzy₁, hy₁⟩ :=
      CEBDD.exists_match_of_ce_reachable hb₂ hb₁ hz₂ hz₁ heq.symm (hreach₂ u₂)
    rcases CEBDD.cerobdd_match_edge hb₂ hb₁ hzy₂ hzy₁ hy₁ with
      ⟨hcontra, _, _⟩ | ⟨_, u₁, hu₂, rfl, _, _, _⟩
    · cases hcontra
    · cases hu₂
      exact ⟨u₁, hy₁⟩
  let f : V₁ → V₂ := fun u₁ ↦ Classical.choose (hfwd u₁)
  let g : V₂ → V₁ := fun u₂ ↦ Classical.choose (hbwd u₂)
  have hf_spec : ∀ u₁, b₁.evalEdge hb₁.ordered ⟨.inl u₁, false⟩ =
      b₂.evalEdge hb₂.ordered ⟨.inl (f u₁), false⟩ := fun u₁ ↦ Classical.choose_spec (hfwd u₁)
  have hg_spec : ∀ u₂, b₂.evalEdge hb₂.ordered ⟨.inl u₂, false⟩ =
      b₁.evalEdge hb₁.ordered ⟨.inl (g u₂), false⟩ := fun u₂ ↦ Classical.choose_spec (hbwd u₂)
  have hfg : Function.RightInverse g f := by
    intro u₂
    have h := (hf_spec (g u₂)).symm.trans (hg_spec u₂).symm
    have hinj := CEBDD.evalEdge_injective_of_isCEROBDD hb₂ (fun _ hc ↦ by cases hc)
      (fun _ hc ↦ by cases hc) h
    exact Sum.inl.inj (congrArg CEEdge.target hinj)
  have hgf : Function.LeftInverse g f := by
    intro u₁
    have h := (hg_spec (f u₁)).symm.trans (hf_spec u₁).symm
    have hinj := CEBDD.evalEdge_injective_of_isCEROBDD hb₁ (fun _ hc ↦ by cases hc)
      (fun _ hc ↦ by cases hc) h
    exact Sum.inl.inj (congrArg CEEdge.target hinj)
  let eqv : V₁ ≃ V₂ := ⟨f, g, hgf, hfg⟩
  have heqv_apply : ∀ u₁, eqv u₁ = f u₁ := fun _ ↦ rfl
  have hmap_eval : ∀ x : CEEdge V₁,
      b₂.evalEdge hb₂.ordered (x.map eqv) = b₁.evalEdge hb₁.ordered x := by
    intro x
    rcases x with ⟨t, comp⟩
    cases t with
    | inr c =>
      funext a
      simp [CEEdge.map]
    | inl u₁ =>
      cases comp
      · exact (hf_spec u₁).symm
      · have h1 : (⟨.inl u₁, true⟩ : CEEdge V₁) =
            (⟨.inl u₁, false⟩ : CEEdge V₁).complement := rfl
        have h2 : (⟨.inl u₁, true⟩ : CEEdge V₁).map eqv =
            (⟨.inl (f u₁), false⟩ : CEEdge V₂).complement := rfl
        rw [h2, h1, CEBDD.evalEdge_complement, CEBDD.evalEdge_complement, hf_spec u₁]
  have hmap_zero : ∀ x : CEEdge V₁, x.UsesOnlyZeroLeaf → (x.map eqv).UsesOnlyZeroLeaf := by
    intro x hx c hc
    rcases x with ⟨t, comp⟩
    cases t with
    | inl u => cases hc
    | inr l =>
      simp only [CEEdge.target_map, Sum.map_inr, id_eq] at hc
      cases hc
      exact hx _ rfl
  have hvar : ∀ u₁ : V₁, b₂.var (eqv u₁) = b₁.var u₁ := by
    intro u₁
    rcases CEBDD.cerobdd_match_edge hb₁ hb₂ (fun _ hc ↦ by cases hc) (fun _ hc ↦ by cases hc)
      (hf_spec u₁) with ⟨hc, _, _⟩ | ⟨_, _, hu₁, hv₂, hveq, _, _⟩
    · cases hc
    · cases hu₁; cases hv₂; exact hveq.symm
  have hhigh : ∀ u₁ : V₁, b₂.high (eqv u₁) = (b₁.high u₁).map eqv := by
    intro u₁
    rcases CEBDD.cerobdd_match_edge hb₁ hb₂ (fun _ hc ↦ by cases hc) (fun _ hc ↦ by cases hc)
      (hf_spec u₁) with ⟨hc, _, _⟩ | ⟨_, _, hu₁, hv₂, _, hhi, _⟩
    · cases hc
    · cases hu₁; cases hv₂
      apply CEBDD.evalEdge_injective_of_isCEROBDD hb₂
        (hb₂.minato.only_zero_leaf_high _) (hmap_zero _ (hb₁.minato.only_zero_leaf_high u₁))
      rw [hmap_eval, heqv_apply]
      simpa using hhi.symm
  have hlow : ∀ u₁ : V₁, b₂.low (eqv u₁) = (b₁.low u₁).map eqv := by
    intro u₁
    rcases CEBDD.cerobdd_match_edge hb₁ hb₂ (fun _ hc ↦ by cases hc) (fun _ hc ↦ by cases hc)
      (hf_spec u₁) with ⟨hc, _, _⟩ | ⟨_, _, hu₁, hv₂, _, _, hlo⟩
    · cases hc
    · cases hu₁; cases hv₂
      apply CEBDD.evalEdge_injective_of_isCEROBDD hb₂
        (hb₂.minato.only_zero_leaf_low _) (hmap_zero _ (hb₁.minato.only_zero_leaf_low u₁))
      rw [hmap_eval, heqv_apply]
      simpa using hlo.symm
  have hroot : r₁.map eqv = r₂ := by
    apply CEBDD.evalEdge_injective_of_isCEROBDD hb₂ (hmap_zero r₁ hz₁) hz₂
    rw [hmap_eval, heq]
  refine ⟨⟨eqv, hvar, hhigh, hlow, hroot⟩, fun e' ↦ ?_⟩
  ext u₁
  have h1 : b₂.evalEdge hb₂.ordered ⟨.inl (e'.vertexEquiv u₁), false⟩ =
      b₁.evalEdge hb₁.ordered ⟨.inl u₁, false⟩ := by
    simpa [CEEdge.map] using e'.evalEdge_map hb₁.ordered hb₂.ordered ⟨.inl u₁, false⟩
  have h2 := h1.trans (hf_spec u₁)
  exact Sum.inl.inj (congrArg CEEdge.target
    (CEBDD.evalEdge_injective_of_isCEROBDD hb₂ (fun _ hc ↦ by cases hc)
      (fun _ hc ↦ by cases hc) h2))

/-- Complementing the root edge of a Minato-canonical CE-ROBDD represents `¬f` on the exact same
underlying DAG while preserving all Minato constraints and reachability (`main.tex:352`). -/
theorem minato_negation_shares_dag {n : ℕ} {V : Type*} {b : CEBDD n V} {r : CEEdge V}
    (hb : b.IsCEROBDD) (hz : r.UsesOnlyZeroLeaf) (hreach : b.AllReachableFrom r) :
    r.complement.UsesOnlyZeroLeaf ∧ b.AllReachableFrom r.complement ∧
      b.evalEdge hb.ordered r.complement = bfNot (b.evalEdge hb.ordered r) :=
  ⟨CEEdge.usesOnlyZeroLeaf_complement hz, hreach, CEBDD.evalEdge_complement hb.ordered r⟩

/-- Concrete 2-vertex Minato-canonical CE-ROBDD computing `x₀ ⊕ x₁` (demonstrating the node-sharing
reduction from 3 internal vertices in `xor2ROBDD` to 2 internal vertices via a complemented edge,
`main.tex:352`). -/
def xor2CEBDD : CEBDD 2 (Fin 2) where
  var := fun v ↦ v
  high := fun v ↦
    match v.val with
    | 0 => ⟨.inl 1, true⟩
    | _ => CEEdge.one
  low := fun v ↦
    match v.val with
    | 0 => ⟨.inl 1, false⟩
    | _ => CEEdge.zero

/-- Unconditional non-degenerate witness: `xor2CEBDD` is a reachable Minato-canonical CE-ROBDD
computing `bfXor (bfVar 0) (bfVar 1)`. -/
theorem xor2CEBDD_spec :
    ∃ (h : xor2CEBDD.IsCEROBDD),
      (⟨.inl 0, false⟩ : CEEdge (Fin 2)).UsesOnlyZeroLeaf ∧
      xor2CEBDD.AllReachableFrom ⟨.inl 0, false⟩ ∧
      xor2CEBDD.evalEdge h.ordered ⟨.inl 0, false⟩ = bfXor (bfVar 0) (bfVar 1) := by
  have hord : xor2CEBDD.IsOrdered := by
    refine ⟨fun u w hw ↦ ?_, fun u w hw ↦ ?_⟩
    · rcases u with ⟨_ | _ | k, hk⟩
      · simp only [xor2CEBDD, Sum.inl.injEq] at hw
        subst hw; change (0 : ℕ) < 1; omega
      · simp [xor2CEBDD, CEEdge.one] at hw
      · omega
    · rcases u with ⟨_ | _ | k, hk⟩
      · simp only [xor2CEBDD, Sum.inl.injEq] at hw
        subst hw; change (0 : ℕ) < 1; omega
      · simp [xor2CEBDD, CEEdge.zero] at hw
      · omega
  have hred : xor2CEBDD.IsReduced := by
    refine ⟨fun u h ↦ ?_, fun u v hv _ _ ↦ ?_⟩
    · rcases u with ⟨_ | _ | k, hk⟩
      · simp [xor2CEBDD] at h
      · simp [xor2CEBDD, CEEdge.zero, CEEdge.one] at h
      · omega
    · exact hv
  have hmin : xor2CEBDD.IsMinatoCanonical := by
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · rcases u with ⟨_ | _ | k, hk⟩
      · exact CEEdge.usesOnlyZeroLeaf_inl _ _
      · exact CEEdge.usesOnlyZeroLeaf_one
      · omega
    · rcases u with ⟨_ | _ | k, hk⟩
      · exact CEEdge.usesOnlyZeroLeaf_inl _ _
      · exact CEEdge.usesOnlyZeroLeaf_zero
      · omega
    · rcases u with ⟨_ | _ | k, hk⟩
      · rfl
      · exact CEEdge.comp_zero
      · omega
  have hce : xor2CEBDD.IsCEROBDD := ⟨hord, hred, hmin⟩
  have hreach : xor2CEBDD.AllReachableFrom ⟨.inl 0, false⟩ := by
    intro v
    rcases v with ⟨_ | _ | k, hk⟩
    · exact .refl (.inl 0)
    · exact .stepLow (.refl (.inl 0)) rfl
    · omega
  refine ⟨hce, CEEdge.usesOnlyZeroLeaf_inl _ _, hreach, ?_⟩
  have hvar0 : xor2CEBDD.var 0 = 0 := rfl
  have hhi0 : xor2CEBDD.high 0 = ⟨.inl 1, true⟩ := rfl
  have hlo0 : xor2CEBDD.low 0 = ⟨.inl 1, false⟩ := rfl
  have hvar1 : xor2CEBDD.var 1 = 1 := rfl
  have hhi1 : xor2CEBDD.high 1 = CEEdge.one := rfl
  have hlo1 : xor2CEBDD.low 1 = CEEdge.zero := rfl
  funext a
  rw [CEBDD.evalEdge_inl hord 0 false a, hvar0, hhi0, hlo0, Bool.false_xor]
  cases ha0 : a 0
  · simp only [Bool.cond_false]
    rw [CEBDD.evalEdge_inl hord 1 false a, hvar1, hhi1, hlo1,
      CEBDD.evalEdge_one, CEBDD.evalEdge_zero, Bool.false_xor]
    cases ha1 : a 1 <;> simp [bfXor_eval, bfVar_eval, ha0, ha1]
  · simp only [Bool.cond_true]
    rw [CEBDD.evalEdge_inl hord 1 true a, hvar1, hhi1, hlo1,
      CEBDD.evalEdge_one, CEBDD.evalEdge_zero, Bool.true_xor]
    cases ha1 : a 1 <;> simp [bfXor_eval, bfVar_eval, ha0, ha1]

end Papers.arxiv_2305_00039
