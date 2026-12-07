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
public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Binary Decision Diagrams, OBDDs, ROBDDs, and Bryant Canonicity

Formalizes Appendix B.2 (`main.tex:334-346`) of Capogrosso et al., *HermesBDD: A Multi-Core and
Multi-Platform Binary Decision Diagram Package* (`arXiv:2305.00039`).

## Main definitions

- `BDD`: tuple `[V, h, l, v]` of internal vertices, high/low edges into `V ⊕ Bool`, and
  variable labels (`main.tex:337`).
- `BDD.IsRanked`, `BDD.toBranchingProgramGraph`, `BDD.toBranchingProgram`: acyclicity rank and
  canonical bridge to `Cslib.BranchingPrograms.BranchingProgram`.
- `BDD.IsOrdered`, `BDD.IsReduced`, `BDD.IsROBDD`: ordered and reduced ordered BDD predicates
  (`main.tex:339-345`).
- `BDD.evalOrdered`: semantics of an ordered BDD via Shannon decomposition.
- `BDD.FollowsPath`, `BDD.Reachable`, `BDD.AllReachableFrom`: root-to-leaf path semantics and
  vertex reachability (`main.tex:339, 346`).
- `RootedBDDIso`: rooted BDD isomorphism preserving variables, edges, and root.
- `BDD.IsROBDDBy`: ROBDD with respect to an arbitrary variable ordering `Equiv.Perm (Fin n)`.

## Main results

- `BDD.eval_toBranchingProgram`: exact semantic agreement with
  `Cslib.BranchingPrograms.BranchingProgram.eval`.
- `BDD.followsPath_vars_pairwise_lt`, `BDD.followsPath_vars_nodup`,
  `BDD.evalOrdered_eq_true_iff_exists_followsPath`: path-ordering and path-to-1-terminal
  characterization (`main.tex:339, 346`).
- `BDD.evalOrdered_injective_of_isROBDD`: distinct nodes in an ROBDD compute distinct Boolean
  functions.
- `robdd_canonical_iso`: **Bryant's Canonicity Theorem** (`main.tex:341`): any two reachable
  ROBDDs computing the same Boolean function are uniquely isomorphic.
- `exists_canonical_robdd`: every Boolean function `f : BooleanFunction n` admits a finite
  reachable ROBDD computing `f` (with variable-order generalization `robdd_canonical_iso_by`).
- `xor2ROBDD_isROBDD`: concrete non-degenerate 3-vertex ROBDD witness computing `x₀ ⊕ x₁`.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib Cslib.BranchingPrograms

/-! ### BDD tuples and acyclicity bridge to `Cslib.BranchingPrograms` -/

/-- A binary decision diagram `[V, h, l, v]` over `n` Boolean variables (`main.tex:337`), where
`V` is the set of internal vertices, `high` and `low` map vertices to internal vertices or
terminal leaves `{0, 1}`, and `var` assigns a variable to each vertex. -/
@[ext]
structure BDD (n : ℕ) (V : Type*) where
  /-- High (`1`-branch) edge function `h : V → V ∪ {0, 1}`. -/
  high : V → V ⊕ Bool
  /-- Low (`0`-branch) edge function `l : V → V ∪ {0, 1}`. -/
  low : V → V ⊕ Bool
  /-- Variable `v : V → Fin n` associated to each internal vertex. -/
  var : V → Fin n

namespace BDD

variable {n : ℕ} {V V₁ V₂ : Type*}

/-- Acyclicity rank on a BDD: `rank` strictly decreases along every edge to an internal vertex. -/
structure IsRanked (b : BDD n V) (rank : V → ℕ) : Prop where
  /-- Every high edge to an internal vertex strictly decreases `rank`. -/
  high_lt : ∀ u w, b.high u = Sum.inl w → rank w < rank u
  /-- Every low edge to an internal vertex strictly decreases `rank`. -/
  low_lt : ∀ u w, b.low u = Sum.inl w → rank w < rank u

/-- An ordered BDD (OBDD, `main.tex:339`): along every edge to an internal vertex, the variable
index strictly increases. -/
structure IsOrdered (b : BDD n V) : Prop where
  /-- Every high edge to an internal vertex strictly increases the variable index. -/
  high_lt : ∀ u w, b.high u = Sum.inl w → b.var u < b.var w
  /-- Every low edge to an internal vertex strictly increases the variable index. -/
  low_lt : ∀ u w, b.low u = Sum.inl w → b.var u < b.var w

/-- A reduced BDD (`main.tex:341-345`): contains no redundant nodes (`h(u) = l(u)`) and no
duplicated nodes sharing `(var, high, low)`. -/
structure IsReduced (b : BDD n V) : Prop where
  /-- Rule 1: no internal vertex has identical high and low children. -/
  no_redundant : ∀ u : V, b.high u ≠ b.low u
  /-- Rule 2: no two distinct internal vertices share the same variable and children. -/
  no_duplicate : ∀ u₁ u₂ : V,
    b.var u₁ = b.var u₂ → b.high u₁ = b.high u₂ → b.low u₁ = b.low u₂ → u₁ = u₂

/-- A reduced ordered BDD (ROBDD, `main.tex:341`). -/
structure IsROBDD (b : BDD n V) : Prop where
  /-- Ordering invariant. -/
  ordered : b.IsOrdered
  /-- Reduction invariant. -/
  reduced : b.IsReduced

/-- Every ordered BDD is acyclic with explicit decreasing rank `u ↦ n - (b.var u).val`. -/
theorem IsOrdered.isRanked {b : BDD n V} (hb : b.IsOrdered) :
    b.IsRanked (fun u ↦ n - (b.var u).val) where
  high_lt u w h := by
    have hlt := hb.high_lt u w h
    have hw := (b.var w).isLt
    omega
  low_lt u w h := by
    have hlt := hb.low_lt u w h
    have hw := (b.var w).isLt
    omega

/-- Convert a ranked acyclic BDD with start node `start` into a canonical
`Cslib.BranchingPrograms.BranchingProgram.Graph` over `Fin n` and `Bool`. -/
def toBranchingProgramGraph (b : BDD n V) (rank : V → ℕ) (hr : b.IsRanked rank)
    (start : V ⊕ Bool) : BranchingProgram.Graph (Fin n) Bool (V ⊕ Bool) where
  start := start
  node
    | .inr c => .sink c
    | .inl u => .branch (b.var u) (fun bit ↦ cond bit (b.high u) (b.low u))
  rank
    | .inr _ => 0
    | .inl u => rank u + 1
  rank_lt v i next a hnode := by
    cases v with
    | inr c => cases hnode
    | inl u =>
      simp only [BranchingProgram.Step.branch.injEq] at hnode
      rcases hnode with ⟨_, rfl⟩
      cases a
      · cases hlow : b.low u with
        | inr _ => exact Nat.zero_lt_succ _
        | inl w => exact Nat.succ_lt_succ (hr.low_lt u w hlow)
      · cases hhigh : b.high u with
        | inr _ => exact Nat.zero_lt_succ _
        | inl w => exact Nat.succ_lt_succ (hr.high_lt u w hhigh)

/-- Convert a finite ranked acyclic BDD into a `Cslib.BranchingPrograms.BranchingProgram`. -/
noncomputable def toBranchingProgram [Fintype V] (b : BDD n V) (rank : V → ℕ)
    (hr : b.IsRanked rank) (start : V ⊕ Bool) : BranchingProgram (Fin n) Bool :=
  (b.toBranchingProgramGraph rank hr start).toBranchingProgram

/-! ### Ordered BDD evaluation and path semantics -/

/-- The variable level of a BDD node (`(b.var u).val` for internal nodes, `n` for terminals). -/
def nodeLevel (b : BDD n V) : V ⊕ Bool → ℕ
  | .inl u => (b.var u).val
  | .inr _ => n

/-- The level of an internal vertex `u` is `(b.var u).val`. -/
@[simp] theorem nodeLevel_inl (b : BDD n V) (u : V) : b.nodeLevel (.inl u) = (b.var u).val := by
  rfl

/-- The level of a terminal leaf is `n`. -/
@[simp] theorem nodeLevel_inr (b : BDD n V) (c : Bool) : b.nodeLevel (.inr c) = n := by rfl

private theorem nodeLevel_high_gt {b : BDD n V} (hb : b.IsOrdered) (u : V) :
    (b.var u).val < b.nodeLevel (b.high u) := by
  cases h : b.high u with
  | inr _ => exact (b.var u).isLt
  | inl w => exact hb.high_lt u w h

private theorem nodeLevel_low_gt {b : BDD n V} (hb : b.IsOrdered) (u : V) :
    (b.var u).val < b.nodeLevel (b.low u) := by
  cases h : b.low u with
  | inr _ => exact (b.var u).isLt
  | inl w => exact hb.low_lt u w h

private theorem nodeLevel_child_gt {b : BDD n V} (hb : b.IsOrdered) (u : V) (bit : Bool) :
    (b.var u).val < b.nodeLevel (cond bit (b.high u) (b.low u)) := by
  cases bit
  · exact nodeLevel_low_gt hb u
  · exact nodeLevel_high_gt hb u

private theorem sub_nodeLevel_child_le {b : BDD n V} (hb : b.IsOrdered) (u : V) (bit : Bool)
    {k : ℕ} (hk : n - b.nodeLevel (.inl u) ≤ k + 1) :
    n - b.nodeLevel (cond bit (b.high u) (b.low u)) ≤ k := by
  have hgt := nodeLevel_child_gt hb u bit
  have hlt := (b.var u).isLt
  rw [nodeLevel_inl] at hk
  omega

private theorem sub_nodeLevel_high_le {b : BDD n V} (hb : b.IsOrdered) (u : V)
    {k : ℕ} (hk : n - b.nodeLevel (.inl u) ≤ k + 1) :
    n - b.nodeLevel (b.high u) ≤ k :=
  sub_nodeLevel_child_le hb u true hk

private theorem sub_nodeLevel_low_le {b : BDD n V} (hb : b.IsOrdered) (u : V)
    {k : ℕ} (hk : n - b.nodeLevel (.inl u) ≤ k + 1) :
    n - b.nodeLevel (b.low u) ≤ k :=
  sub_nodeLevel_child_le hb u false hk

private def evalOrderedAux (b : BDD n V) (a : BitString n) : ℕ → V ⊕ Bool → Bool
  | _, .inr c => c
  | 0, .inl _ => false
  | k + 1, .inl u =>
    evalOrderedAux b a k (cond (a (b.var u)) (b.high u) (b.low u))

private theorem evalOrderedAux_inr (b : BDD n V) (a : BitString n) (k : ℕ) (c : Bool) :
    evalOrderedAux b a k (.inr c) = c := by
  cases k <;> rfl

private theorem evalOrderedAux_indep {b : BDD n V} (hb : b.IsOrdered) (a : BitString n) :
    ∀ (k₁ k₂ : ℕ) (x : V ⊕ Bool),
      n - b.nodeLevel x ≤ k₁ → n - b.nodeLevel x ≤ k₂ →
      evalOrderedAux b a k₁ x = evalOrderedAux b a k₂ x := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ x hx₁ _
    cases x with
    | inr c => simp [evalOrderedAux_inr]
    | inl u =>
      have hlt : (b.var u).val < n := (b.var u).isLt
      rw [nodeLevel_inl] at hx₁
      omega
  | succ k₁ ih =>
    intro k₂ x hx₁ hx₂
    cases x with
    | inr c => simp [evalOrderedAux_inr]
    | inl u =>
      cases k₂ with
      | zero =>
        have hlt : (b.var u).val < n := (b.var u).isLt
        rw [nodeLevel_inl] at hx₂
        omega
      | succ k₂ =>
        simp only [evalOrderedAux]
        exact ih k₂ _ (sub_nodeLevel_child_le hb u _ hx₁) (sub_nodeLevel_child_le hb u _ hx₂)

/-- Evaluate a node of an ordered BDD on a Boolean assignment `a : BitString n` (`main.tex:335`). -/
def evalOrdered (b : BDD n V) (_hb : b.IsOrdered) (x : V ⊕ Bool) : BooleanFunction n :=
  fun a ↦ evalOrderedAux b a n x

/-- Terminal leaf evaluation in an ordered BDD. -/
@[simp] theorem evalOrdered_inr {b : BDD n V} (hb : b.IsOrdered) (c : Bool) (a : BitString n) :
    b.evalOrdered hb (.inr c) a = c := by
  unfold evalOrdered
  exact evalOrderedAux_inr b a n c

/-- Internal vertex evaluation in an ordered BDD follows Shannon branching on `b.var u`. -/
theorem evalOrdered_inl {b : BDD n V} (hb : b.IsOrdered) (u : V) (a : BitString n) :
    b.evalOrdered hb (.inl u) a =
      cond (a (b.var u)) (b.evalOrdered hb (b.high u) a) (b.evalOrdered hb (b.low u) a) := by
  unfold evalOrdered
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (b.var u).isLt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [evalOrderedAux]
  have hind := evalOrderedAux_indep hb a m (m + 1)
    (cond (a (b.var u)) (b.high u) (b.low u))
    (sub_nodeLevel_child_le hb u _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  rw [hind]
  cases a (b.var u) <;> rfl

/-- Evaluating an ordered BDD agrees with `Cslib.BranchingPrograms.BranchingProgram.eval`. -/
theorem eval_toBranchingProgram [Fintype V] (b : BDD n V) (hb : b.IsOrdered)
    (start : V ⊕ Bool) (a : BitString n) :
    (b.toBranchingProgram (fun u ↦ n - (b.var u).val) hb.isRanked start).eval a =
      b.evalOrdered hb start a := by
  unfold toBranchingProgram
  rw [BranchingProgram.Graph.eval_toBranchingProgram]
  suffices ∀ (k : ℕ) (x : V ⊕ Bool), n - b.nodeLevel x ≤ k →
      (b.toBranchingProgramGraph (fun u ↦ n - (b.var u).val) hb.isRanked start).evalNode a x =
        b.evalOrdered hb x a from
    this n start (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro x hx
    cases x with
    | inr c =>
      rw [BranchingProgram.Graph.evalNode_sink a (v := Sum.inr c) (b := c) rfl, evalOrdered_inr]
    | inl u =>
      have hlt := (b.var u).isLt
      rw [nodeLevel_inl] at hx
      omega
  | succ k ih =>
    intro x hx
    cases x with
    | inr c =>
      rw [BranchingProgram.Graph.evalNode_sink a (v := Sum.inr c) (b := c) rfl, evalOrdered_inr]
    | inl u =>
      rw [BranchingProgram.Graph.evalNode_branch a (v := Sum.inl u) (i := b.var u)
        (next := fun bit ↦ cond bit (b.high u) (b.low u)) rfl]
      rw [evalOrdered_inl hb u a]
      have hrec := ih _ (sub_nodeLevel_child_le hb u (a (b.var u)) hx)
      cases hbit : a (b.var u) <;> simpa [hbit] using hrec

/-- An internal vertex in an ordered BDD represents Shannon decomposition via `iteOp`. -/
theorem evalOrdered_inl_eq_iteOp {b : BDD n V} (hb : b.IsOrdered) (u : V) :
    b.evalOrdered hb (.inl u) =
      iteOp (bfVar (b.var u)) (b.evalOrdered hb (b.high u)) (b.evalOrdered hb (b.low u)) := by
  funext a
  rw [evalOrdered_inl hb u a, iteOp_eval, bfVar_eval]

/-- `FollowsPath b a x p c` holds when starting at node `x` under assignment `a` traverses the
internal vertex list `p` and terminates at leaf `c` (`main.tex:339, 346`). -/
inductive FollowsPath (b : BDD n V) (a : BitString n) : V ⊕ Bool → List V → Bool → Prop
  /-- At a terminal leaf `c`, the remaining path is empty and ends at `c`. -/
  | leaf (c : Bool) : FollowsPath b a (.inr c) [] c
  /-- At an internal vertex `u`, follow the `high` or `low` edge according to `a (b.var u)`. -/
  | step (u : V) (p : List V) (c : Bool) :
      FollowsPath b a (cond (a (b.var u)) (b.high u) (b.low u)) p c →
      FollowsPath b a (.inl u) (u :: p) c

/-- Along any path in an ordered BDD, all subsequent vertices have variable index at least the
starting level. -/
private theorem followsPath_mem_var_ge {b : BDD n V} (hb : b.IsOrdered) {a : BitString n}
    {x : V ⊕ Bool} {p : List V} {c : Bool} (hp : b.FollowsPath a x p c) :
    ∀ v ∈ p, b.nodeLevel x ≤ (b.var v).val := by
  induction hp with
  | leaf _ =>
    intro v hv
    cases hv
  | step u p c hnext ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact le_rfl
    · have h1 := ih v hv'
      have h2 := nodeLevel_child_gt hb u (a (b.var u))
      rw [nodeLevel_inl]
      exact le_of_lt (Nat.lt_of_lt_of_le h2 h1)

/-- Along any path in an ordered BDD, variables appear in strictly increasing order
(`main.tex:339`). -/
theorem followsPath_vars_pairwise_lt {b : BDD n V} (hb : b.IsOrdered) {a : BitString n}
    {x : V ⊕ Bool} {p : List V} {c : Bool} (hp : b.FollowsPath a x p c) :
    (p.map b.var).Pairwise (· < ·) := by
  induction hp with
  | leaf _ => exact List.Pairwise.nil
  | step u p c hnext ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro j hj
    rcases List.mem_map.mp hj with ⟨w, hw, rfl⟩
    have h1 := followsPath_mem_var_ge hb hnext w hw
    have h2 := nodeLevel_child_gt hb u (a (b.var u))
    exact Nat.lt_of_lt_of_le h2 h1

/-- Along any path in an ordered BDD, every variable is encountered at most once
(`main.tex:339`). -/
theorem followsPath_vars_nodup {b : BDD n V} (hb : b.IsOrdered) {a : BitString n}
    {x : V ⊕ Bool} {p : List V} {c : Bool} (hp : b.FollowsPath a x p c) :
    (p.map b.var).Nodup :=
  (followsPath_vars_pairwise_lt hb hp).imp ne_of_lt

/-- Every path in an ordered BDD terminates at the value computed by `evalOrdered`. -/
theorem followsPath_terminal_eq_evalOrdered {b : BDD n V} (hb : b.IsOrdered) {a : BitString n}
    {x : V ⊕ Bool} {p : List V} {c : Bool} (hp : b.FollowsPath a x p c) :
    c = b.evalOrdered hb x a := by
  induction hp with
  | leaf c => simp
  | step u p c hnext ih =>
    rw [ih, evalOrdered_inl hb u a]
    cases a (b.var u) <;> rfl

/-- Every node of an ordered BDD has a path terminating at `b.evalOrdered hb x a`. -/
theorem exists_followsPath {b : BDD n V} (hb : b.IsOrdered) (x : V ⊕ Bool) (a : BitString n) :
    ∃ p : List V, b.FollowsPath a x p (b.evalOrdered hb x a) := by
  suffices ∀ (k : ℕ) (y : V ⊕ Bool), n - b.nodeLevel y ≤ k →
      ∃ p : List V, b.FollowsPath a y p (b.evalOrdered hb y a) from
    this n x (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy
    cases y with
    | inr c => exact ⟨[], by rw [evalOrdered_inr]; exact .leaf c⟩
    | inl u =>
      have hlt := (b.var u).isLt
      rw [nodeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy
    cases y with
    | inr c => exact ⟨[], by rw [evalOrdered_inr]; exact .leaf c⟩
    | inl u =>
      obtain ⟨p, hp⟩ := ih _ (sub_nodeLevel_child_le hb u (a (b.var u)) hy)
      refine ⟨u :: p, .step u p _ ?_⟩
      rw [evalOrdered_inl hb u a]
      cases hbit : a (b.var u) <;> simpa [hbit] using hp

/-- **Path-to-1-terminal semantics** (`main.tex:346`): an ordered BDD evaluates to `1` on
assignment `a` iff following `a` from the root reaches the `1`-terminal. -/
theorem evalOrdered_eq_true_iff_exists_followsPath {b : BDD n V} (hb : b.IsOrdered)
    (x : V ⊕ Bool) (a : BitString n) :
    b.evalOrdered hb x a = true ↔ ∃ p : List V, b.FollowsPath a x p true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_followsPath hb x a
    exact ⟨p, h ▸ hp⟩
  · rintro ⟨p, hp⟩
    exact (followsPath_terminal_eq_evalOrdered hb hp).symm

/-! ### Reachability and semantic properties of ROBDDs -/

/-- Node reachability in a BDD via zero or more high/low edge steps. -/
inductive Reachable (b : BDD n V) : V ⊕ Bool → V ⊕ Bool → Prop
  /-- Reflexivity: every node is reachable from itself. -/
  | refl (x : V ⊕ Bool) : Reachable b x x
  /-- Step along the high (`1`) edge of an internal vertex. -/
  | stepHigh {x y : V ⊕ Bool} {u : V} :
      Reachable b x (.inl u) → b.high u = y → Reachable b x y
  /-- Step along the low (`0`) edge of an internal vertex. -/
  | stepLow {x y : V ⊕ Bool} {u : V} :
      Reachable b x (.inl u) → b.low u = y → Reachable b x y

/-- Every internal vertex of `b` is reachable from the root `r`. -/
def AllReachableFrom (b : BDD n V) (r : V ⊕ Bool) : Prop :=
  ∀ u : V, b.Reachable r (.inl u)

/-- An ordered BDD node does not depend on any variable strictly preceding its level. -/
theorem not_dependsOn_evalOrdered_of_lt {b : BDD n V} (hb : b.IsOrdered) (x : V ⊕ Bool)
    {i : Fin n} (hi : i.val < b.nodeLevel x) :
    ¬DependsOn (b.evalOrdered hb x) i := by
  suffices ∀ (k : ℕ) (y : V ⊕ Bool), n - b.nodeLevel y ≤ k → i.val < b.nodeLevel y →
      ¬DependsOn (b.evalOrdered hb y) i from
    this n x (Nat.sub_le _ _) hi
  intro k
  induction k with
  | zero =>
    intro y hy _
    cases y with
    | inr c =>
      rw [not_dependsOn_iff]
      funext a
      simp
    | inl u =>
      have hlt := (b.var u).isLt
      rw [nodeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy hiy
    cases y with
    | inr c =>
      rw [not_dependsOn_iff]
      funext a
      simp
    | inl u =>
      rw [not_dependsOn_iff]
      rw [nodeLevel_inl] at hiy
      have hne : b.var u ≠ i := fun heq ↦ by omega
      have hhi_gt := nodeLevel_high_gt hb u
      have hlo_gt := nodeLevel_low_gt hb u
      have hhi := (not_dependsOn_iff _ _).mp
        (ih (b.high u) (sub_nodeLevel_high_le hb u hy) (lt_trans hiy hhi_gt))
      have hlo := (not_dependsOn_iff _ _).mp
        (ih (b.low u) (sub_nodeLevel_low_le hb u hy) (lt_trans hiy hlo_gt))
      funext a
      simp only [cofactor_eval, evalOrdered_inl hb u, Function.update_of_ne hne]
      cases a (b.var u)
      · simpa only [Bool.cond_false, cofactor_eval] using congrFun hlo a
      · simpa only [Bool.cond_true, cofactor_eval] using congrFun hhi a

/-- Positive cofactor of an internal ordered-BDD node at its own variable equals its high child. -/
theorem cofactor_evalOrdered_inl_true {b : BDD n V} (hb : b.IsOrdered) (u : V) :
    cofactor (b.evalOrdered hb (.inl u)) (b.var u) true = b.evalOrdered hb (b.high u) := by
  have hnd := not_dependsOn_evalOrdered_of_lt hb (b.high u) (nodeLevel_high_gt hb u)
  funext a
  simp only [cofactor_eval, evalOrdered_inl hb u, Function.update_self, Bool.cond_true]
  simpa only [cofactor_eval] using congrFun (cofactor_eq_self_of_not_dependsOn hnd true) a

/-- Negative cofactor of an internal ordered-BDD node at its own variable equals its low child. -/
theorem cofactor_evalOrdered_inl_false {b : BDD n V} (hb : b.IsOrdered) (u : V) :
    cofactor (b.evalOrdered hb (.inl u)) (b.var u) false = b.evalOrdered hb (b.low u) := by
  have hnd := not_dependsOn_evalOrdered_of_lt hb (b.low u) (nodeLevel_low_gt hb u)
  funext a
  simp only [cofactor_eval, evalOrdered_inl hb u, Function.update_self, Bool.cond_false]
  simpa only [cofactor_eval] using congrFun (cofactor_eq_self_of_not_dependsOn hnd false) a

/-- In an ROBDD, distinct nodes represent distinct Boolean functions. -/
theorem evalOrdered_injective_of_isROBDD {b : BDD n V} (hb : b.IsROBDD) :
    Function.Injective (b.evalOrdered hb.ordered) := by
  suffices ∀ (k : ℕ) (x y : V ⊕ Bool),
      n - b.nodeLevel x ≤ k → n - b.nodeLevel y ≤ k →
      b.evalOrdered hb.ordered x = b.evalOrdered hb.ordered y → x = y from
    fun x y h ↦ this n x y (Nat.sub_le _ _) (Nat.sub_le _ _) h
  intro k
  induction k with
  | zero =>
    intro x y hx hy heq
    cases x with
    | inl u =>
      have hlt := (b.var u).isLt
      rw [nodeLevel_inl] at hx
      omega
    | inr c₁ =>
      cases y with
      | inl v =>
        have hlt := (b.var v).isLt
        rw [nodeLevel_inl] at hy
        omega
      | inr c₂ =>
        have hval := congrFun heq (fun _ ↦ false)
        simp only [evalOrdered_inr] at hval
        exact congrArg Sum.inr hval
  | succ k ih =>
    intro x y hx hy heq
    cases x with
    | inr c₁ =>
      cases y with
      | inr c₂ =>
        have hval := congrFun heq (fun _ ↦ false)
        simp only [evalOrdered_inr] at hval
        exact congrArg Sum.inr hval
      | inl v =>
        have hc : b.evalOrdered hb.ordered (b.high v) = b.evalOrdered hb.ordered (b.low v) := by
          rw [← cofactor_evalOrdered_inl_true hb.ordered v,
            ← cofactor_evalOrdered_inl_false hb.ordered v, ← heq]
          funext a
          simp
        exact absurd (ih _ _ (sub_nodeLevel_high_le hb.ordered v hy)
          (sub_nodeLevel_low_le hb.ordered v hy) hc) (hb.reduced.no_redundant v)
    | inl u =>
      cases y with
      | inr c₂ =>
        have hc : b.evalOrdered hb.ordered (b.high u) = b.evalOrdered hb.ordered (b.low u) := by
          rw [← cofactor_evalOrdered_inl_true hb.ordered u,
            ← cofactor_evalOrdered_inl_false hb.ordered u, heq]
          funext a
          simp
        exact absurd (ih _ _ (sub_nodeLevel_high_le hb.ordered u hx)
          (sub_nodeLevel_low_le hb.ordered u hx) hc) (hb.reduced.no_redundant u)
      | inl v =>
        rcases lt_trichotomy (b.var u) (b.var v) with hlt | hvar | hgt
        · have hnd := not_dependsOn_evalOrdered_of_lt hb.ordered (.inl v) (i := b.var u) hlt
          rw [← heq, not_dependsOn_iff, cofactor_evalOrdered_inl_true,
            cofactor_evalOrdered_inl_false] at hnd
          exact absurd (ih _ _ (sub_nodeLevel_high_le hb.ordered u hx)
            (sub_nodeLevel_low_le hb.ordered u hx) hnd) (hb.reduced.no_redundant u)
        · have hhi_eq : b.evalOrdered hb.ordered (b.high u) =
              b.evalOrdered hb.ordered (b.high v) := by
            rw [← cofactor_evalOrdered_inl_true hb.ordered u, heq, hvar,
              cofactor_evalOrdered_inl_true hb.ordered v]
          have hlo_eq : b.evalOrdered hb.ordered (b.low u) =
              b.evalOrdered hb.ordered (b.low v) := by
            rw [← cofactor_evalOrdered_inl_false hb.ordered u, heq, hvar,
              cofactor_evalOrdered_inl_false hb.ordered v]
          have hhi_node := ih _ _ (sub_nodeLevel_high_le hb.ordered u hx)
            (sub_nodeLevel_high_le hb.ordered v hy) hhi_eq
          have hlo_node := ih _ _ (sub_nodeLevel_low_le hb.ordered u hx)
            (sub_nodeLevel_low_le hb.ordered v hy) hlo_eq
          exact congrArg Sum.inl (hb.reduced.no_duplicate u v hvar hhi_node hlo_node)
        · have hnd := not_dependsOn_evalOrdered_of_lt hb.ordered (.inl u) (i := b.var v) hgt
          rw [heq, not_dependsOn_iff, cofactor_evalOrdered_inl_true,
            cofactor_evalOrdered_inl_false] at hnd
          exact absurd (ih _ _ (sub_nodeLevel_high_le hb.ordered v hy)
            (sub_nodeLevel_low_le hb.ordered v hy) hnd) (hb.reduced.no_redundant v)

/-- Every internal vertex of an ROBDD genuinely depends on its label variable. -/
theorem dependsOn_var_of_isROBDD {b : BDD n V} (hb : b.IsROBDD) (u : V) :
    DependsOn (b.evalOrdered hb.ordered (.inl u)) (b.var u) := by
  by_contra hnd
  rw [not_dependsOn_iff, cofactor_evalOrdered_inl_true, cofactor_evalOrdered_inl_false] at hnd
  exact hb.reduced.no_redundant u (evalOrdered_injective_of_isROBDD hb hnd)

/-- Cross-ROBDD semantic matching: two nodes in two ROBDDs computing the same Boolean function
have the same structure (both equal terminals, or both internal vertices with equal variable and
semantically equivalent children). -/
private theorem robdd_match_node {b₁ : BDD n V₁} {b₂ : BDD n V₂}
    (hb₁ : b₁.IsROBDD) (hb₂ : b₂.IsROBDD) {x₁ : V₁ ⊕ Bool} {x₂ : V₂ ⊕ Bool}
    (heq : b₁.evalOrdered hb₁.ordered x₁ = b₂.evalOrdered hb₂.ordered x₂) :
    (∃ c, x₁ = .inr c ∧ x₂ = .inr c) ∨
      ∃ u₁ u₂, x₁ = .inl u₁ ∧ x₂ = .inl u₂ ∧ b₁.var u₁ = b₂.var u₂ ∧
        b₁.evalOrdered hb₁.ordered (b₁.high u₁) = b₂.evalOrdered hb₂.ordered (b₂.high u₂) ∧
        b₁.evalOrdered hb₁.ordered (b₁.low u₁) = b₂.evalOrdered hb₂.ordered (b₂.low u₂) := by
  cases x₁ with
  | inr c₁ =>
    cases x₂ with
    | inr c₂ =>
      have hval := congrFun heq (fun _ ↦ false)
      simp only [evalOrdered_inr] at hval
      exact Or.inl ⟨c₁, rfl, congrArg Sum.inr hval.symm⟩
    | inl v =>
      have hdep := dependsOn_var_of_isROBDD hb₂ v
      rw [← heq] at hdep
      have hnd : ¬DependsOn (b₁.evalOrdered hb₁.ordered (.inr c₁)) (b₂.var v) := by
        rw [not_dependsOn_iff]
        funext a
        simp
      exact absurd hdep hnd
  | inl u =>
    cases x₂ with
    | inr c₂ =>
      have hdep := dependsOn_var_of_isROBDD hb₁ u
      rw [heq] at hdep
      have hnd : ¬DependsOn (b₂.evalOrdered hb₂.ordered (.inr c₂)) (b₁.var u) := by
        rw [not_dependsOn_iff]
        funext a
        simp
      exact absurd hdep hnd
    | inl v =>
      have hvar : b₁.var u = b₂.var v := by
        rcases lt_trichotomy (b₁.var u) (b₂.var v) with hlt | hveq | hgt
        · have hnd := not_dependsOn_evalOrdered_of_lt hb₂.ordered (.inl v) (i := b₁.var u) hlt
          rw [← heq] at hnd
          exact absurd (dependsOn_var_of_isROBDD hb₁ u) hnd
        · exact hveq
        · have hnd := not_dependsOn_evalOrdered_of_lt hb₁.ordered (.inl u) (i := b₂.var v) hgt
          rw [heq] at hnd
          exact absurd (dependsOn_var_of_isROBDD hb₂ v) hnd
      refine Or.inr ⟨u, v, rfl, rfl, hvar, ?_, ?_⟩
      · rw [← cofactor_evalOrdered_inl_true hb₁.ordered u, heq, hvar,
          cofactor_evalOrdered_inl_true hb₂.ordered v]
      · rw [← cofactor_evalOrdered_inl_false hb₁.ordered u, heq, hvar,
          cofactor_evalOrdered_inl_false hb₂.ordered v]

private theorem exists_match_of_reachable {b₁ : BDD n V₁} {b₂ : BDD n V₂}
    (hb₁ : b₁.IsROBDD) (hb₂ : b₂.IsROBDD) {r₁ : V₁ ⊕ Bool} {r₂ : V₂ ⊕ Bool}
    (hr : b₁.evalOrdered hb₁.ordered r₁ = b₂.evalOrdered hb₂.ordered r₂)
    {y₁ : V₁ ⊕ Bool} (hreach : b₁.Reachable r₁ y₁) :
    ∃ y₂ : V₂ ⊕ Bool, b₂.Reachable r₂ y₂ ∧
      b₁.evalOrdered hb₁.ordered y₁ = b₂.evalOrdered hb₂.ordered y₂ := by
  induction hreach with
  | refl => exact ⟨r₂, .refl r₂, hr⟩
  | stepHigh _ hhi ih =>
    rcases ih with ⟨y₂, hy₂, heq⟩
    rcases robdd_match_node hb₁ hb₂ heq with ⟨_, hcontra, _⟩ | ⟨_, u₂, hu₁, rfl, _, hhi_eq, _⟩
    · cases hcontra
    · cases hu₁
      exact ⟨b₂.high u₂, .stepHigh hy₂ rfl, hhi ▸ hhi_eq⟩
  | stepLow _ hlo ih =>
    rcases ih with ⟨y₂, hy₂, heq⟩
    rcases robdd_match_node hb₁ hb₂ heq with ⟨_, hcontra, _⟩ | ⟨_, u₂, hu₁, rfl, _, _, hlo_eq⟩
    · cases hcontra
    · cases hu₁
      exact ⟨b₂.low u₂, .stepLow hy₂ rfl, hlo ▸ hlo_eq⟩

/-- Restrict a BDD to the vertices reachable from a root `r`. -/
def restrictReachable (b : BDD n V) (r : V ⊕ Bool) :
    BDD n { u : V // b.Reachable r (.inl u) } where
  high u := match h : b.high u.val with
    | .inl w => .inl ⟨w, .stepHigh u.property h⟩
    | .inr c => .inr c
  low u := match h : b.low u.val with
    | .inl w => .inl ⟨w, .stepLow u.property h⟩
    | .inr c => .inr c
  var u := b.var u.val

/-- The root of `restrictReachable b r`. -/
def restrictReachableRoot (b : BDD n V) (r : V ⊕ Bool) :
    { u : V // b.Reachable r (.inl u) } ⊕ Bool :=
  match r with
  | .inl u => .inl ⟨u, .refl (.inl u)⟩
  | .inr c => .inr c

private def restrictUnembed {b : BDD n V} {r : V ⊕ Bool} :
    { u : V // b.Reachable r (.inl u) } ⊕ Bool → V ⊕ Bool
  | .inl u => .inl u.val
  | .inr c => .inr c

private theorem restrictReachable_isOrdered {b : BDD n V} (hb : b.IsOrdered) (r : V ⊕ Bool) :
    (b.restrictReachable r).IsOrdered where
  high_lt u w h := by
    simp only [restrictReachable] at h
    split at h
    · rename_i w' hhi
      cases h
      exact hb.high_lt u.val w' hhi
    · cases h
  low_lt u w h := by
    simp only [restrictReachable] at h
    split at h
    · rename_i w' hlo
      cases h
      exact hb.low_lt u.val w' hlo
    · cases h

private theorem restrictReachable_isReduced {b : BDD n V} (hb : b.IsReduced) (r : V ⊕ Bool) :
    (b.restrictReachable r).IsReduced where
  no_redundant u h := by
    have h' : b.high u.val = b.low u.val := by
      simp only [restrictReachable] at h
      split at h <;> split at h <;> simp_all
    exact hb.no_redundant u.val h'
  no_duplicate u₁ u₂ hvar hhi hlo := by
    apply Subtype.ext
    have hhi' : b.high u₁.val = b.high u₂.val := by
      simp only [restrictReachable] at hhi
      split at hhi <;> split at hhi <;> simp_all
    have hlo' : b.low u₁.val = b.low u₂.val := by
      simp only [restrictReachable] at hlo
      split at hlo <;> split at hlo <;> simp_all
    exact hb.no_duplicate u₁.val u₂.val hvar hhi' hlo'

private theorem restrictReachable_evalOrdered {b : BDD n V} (hb : b.IsOrdered) (r : V ⊕ Bool)
    (x : { u : V // b.Reachable r (.inl u) } ⊕ Bool) :
    (b.restrictReachable r).evalOrdered (restrictReachable_isOrdered hb r) x =
      b.evalOrdered hb (restrictUnembed x) := by
  suffices ∀ (k : ℕ) (y : { u : V // b.Reachable r (.inl u) } ⊕ Bool),
      n - (b.restrictReachable r).nodeLevel y ≤ k →
      (b.restrictReachable r).evalOrdered (restrictReachable_isOrdered hb r) y =
        b.evalOrdered hb (restrictUnembed y) from
    this n x (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp [restrictUnembed]
    | inl u =>
      have hlt := ((b.restrictReachable r).var u).isLt
      rw [nodeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp [restrictUnembed]
    | inl u =>
      funext a
      simp only [restrictUnembed]
      rw [evalOrdered_inl (restrictReachable_isOrdered hb r) u a, evalOrdered_inl hb u.val a]
      have hun_hi : restrictUnembed ((b.restrictReachable r).high u) = b.high u.val := by
        simp only [restrictReachable]
        split <;> simp [restrictUnembed, *]
      have hun_lo : restrictUnembed ((b.restrictReachable r).low u) = b.low u.val := by
        simp only [restrictReachable]
        split <;> simp [restrictUnembed, *]
      have hhi := congrFun (ih ((b.restrictReachable r).high u)
        (sub_nodeLevel_high_le (restrictReachable_isOrdered hb r) u hy)) a
      have hlo := congrFun (ih ((b.restrictReachable r).low u)
        (sub_nodeLevel_low_le (restrictReachable_isOrdered hb r) u hy)) a
      rw [hun_hi] at hhi
      rw [hun_lo] at hlo
      have hvar : (b.restrictReachable r).var u = b.var u.val := rfl
      rw [hvar]
      cases a (b.var u.val)
      · simpa only [Bool.cond_false] using hlo
      · simpa only [Bool.cond_true] using hhi

private theorem restrictReachable_allReachable (b : BDD n V) (r : V ⊕ Bool) :
    (b.restrictReachable r).AllReachableFrom (b.restrictReachableRoot r) := by
  have hgen : ∀ y : V ⊕ Bool, (hy : b.Reachable r y) →
      match y with
      | .inl u => (b.restrictReachable r).Reachable (b.restrictReachableRoot r) (.inl ⟨u, hy⟩)
      | .inr c => (b.restrictReachable r).Reachable (b.restrictReachableRoot r) (.inr c) := by
    intro y hy
    induction hy with
    | refl =>
      cases r with
      | inl u => exact .refl _
      | inr c => exact .refl _
    | stepHigh hreach hhi ih =>
      rename_i y' u
      cases y' with
      | inl w =>
        have hstep : (b.restrictReachable r).high ⟨u, hreach⟩ =
            .inl ⟨w, .stepHigh hreach hhi⟩ := by
          simp only [restrictReachable]
          split
          · rename_i w' heq
            rw [hhi] at heq
            cases heq
            rfl
          · rename_i c heq
            rw [hhi] at heq
            cases heq
        exact .stepHigh ih hstep
      | inr c =>
        have hstep : (b.restrictReachable r).high ⟨u, hreach⟩ = .inr c := by
          simp only [restrictReachable]
          split
          · rename_i w' heq
            rw [hhi] at heq
            cases heq
          · rename_i c' heq
            rw [hhi] at heq
            cases heq
            rfl
        exact .stepHigh ih hstep
    | stepLow hreach hlo ih =>
      rename_i y' u
      cases y' with
      | inl w =>
        have hstep : (b.restrictReachable r).low ⟨u, hreach⟩ =
            .inl ⟨w, .stepLow hreach hlo⟩ := by
          simp only [restrictReachable]
          split
          · rename_i w' heq
            rw [hlo] at heq
            cases heq
            rfl
          · rename_i c heq
            rw [hlo] at heq
            cases heq
        exact .stepLow ih hstep
      | inr c =>
        have hstep : (b.restrictReachable r).low ⟨u, hreach⟩ = .inr c := by
          simp only [restrictReachable]
          split
          · rename_i w' heq
            rw [hlo] at heq
            cases heq
          · rename_i c' heq
            rw [hlo] at heq
            cases heq
            rfl
        exact .stepLow ih hstep
  intro u
  exact hgen (.inl u.val) u.property

end BDD

/-! ### Bryant's Canonicity Theorem (Appendix B.2, `main.tex:341`) -/

/-- A rooted isomorphism between two BDDs `(b₁, r₁)` and `(b₂, r₂)` over `n` variables. -/
@[ext]
structure RootedBDDIso {n : ℕ} {V₁ V₂ : Type*} (b₁ : BDD n V₁) (r₁ : V₁ ⊕ Bool)
    (b₂ : BDD n V₂) (r₂ : V₂ ⊕ Bool) where
  /-- Bijection between internal vertex sets. -/
  vertexEquiv : V₁ ≃ V₂
  /-- Variable labels are preserved. -/
  map_var : ∀ u : V₁, b₂.var (vertexEquiv u) = b₁.var u
  /-- High edges are preserved. -/
  map_high : ∀ u : V₁, b₂.high (vertexEquiv u) = Sum.map vertexEquiv id (b₁.high u)
  /-- Low edges are preserved. -/
  map_low : ∀ u : V₁, b₂.low (vertexEquiv u) = Sum.map vertexEquiv id (b₁.low u)
  /-- Roots correspond under the vertex bijection. -/
  map_root : Sum.map vertexEquiv id r₁ = r₂

/-- Every rooted isomorphism between ordered BDDs preserves evaluation at every node. -/
theorem RootedBDDIso.evalOrdered_map {n : ℕ} {V₁ V₂ : Type*}
    {b₁ : BDD n V₁} {r₁ : V₁ ⊕ Bool} {b₂ : BDD n V₂} {r₂ : V₂ ⊕ Bool}
    (hb₁ : b₁.IsOrdered) (hb₂ : b₂.IsOrdered) (e : RootedBDDIso b₁ r₁ b₂ r₂)
    (x : V₁ ⊕ Bool) :
    b₂.evalOrdered hb₂ (Sum.map e.vertexEquiv id x) = b₁.evalOrdered hb₁ x := by
  suffices ∀ (k : ℕ) (y : V₁ ⊕ Bool), n - b₁.nodeLevel y ≤ k →
      b₂.evalOrdered hb₂ (Sum.map e.vertexEquiv id y) = b₁.evalOrdered hb₁ y from
    this n x (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp
    | inl u =>
      have hlt := (b₁.var u).isLt
      rw [BDD.nodeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp
    | inl u =>
      funext a
      simp only [Sum.map_inl]
      rw [BDD.evalOrdered_inl hb₂, BDD.evalOrdered_inl hb₁, e.map_var u, e.map_high u,
        e.map_low u]
      have hhi := congrFun (ih (b₁.high u) (BDD.sub_nodeLevel_high_le hb₁ u hy)) a
      have hlo := congrFun (ih (b₁.low u) (BDD.sub_nodeLevel_low_le hb₁ u hy)) a
      cases a (b₁.var u)
      · simpa only [Bool.cond_false] using hlo
      · simpa only [Bool.cond_true] using hhi

/-- **Bryant's Canonicity Theorem** (`main.tex:341`): two reachable ROBDDs over the same variable
order represent the same Boolean function if and only if they are rooted-isomorphic, and the
isomorphism is unique. -/
theorem robdd_canonical_iso {n : ℕ} {V₁ V₂ : Type*}
    {b₁ : BDD n V₁} {r₁ : V₁ ⊕ Bool} {b₂ : BDD n V₂} {r₂ : V₂ ⊕ Bool}
    (hb₁ : b₁.IsROBDD) (hb₂ : b₂.IsROBDD)
    (hreach₁ : b₁.AllReachableFrom r₁) (hreach₂ : b₂.AllReachableFrom r₂)
    (heq : b₁.evalOrdered hb₁.ordered r₁ = b₂.evalOrdered hb₂.ordered r₂) :
    ∃ e : RootedBDDIso b₁ r₁ b₂ r₂, ∀ e' : RootedBDDIso b₁ r₁ b₂ r₂, e' = e := by
  classical
  have hfwd : ∀ u₁ : V₁, ∃ u₂ : V₂,
      b₁.evalOrdered hb₁.ordered (.inl u₁) = b₂.evalOrdered hb₂.ordered (.inl u₂) := by
    intro u₁
    obtain ⟨y₂, _, hy₂⟩ := BDD.exists_match_of_reachable hb₁ hb₂ heq (hreach₁ u₁)
    rcases BDD.robdd_match_node hb₁ hb₂ hy₂ with ⟨_, hcontra, _⟩ | ⟨_, u₂, hu₁, rfl, _, _, _⟩
    · cases hcontra
    · cases hu₁
      exact ⟨u₂, hy₂⟩
  have hbwd : ∀ u₂ : V₂, ∃ u₁ : V₁,
      b₂.evalOrdered hb₂.ordered (.inl u₂) = b₁.evalOrdered hb₁.ordered (.inl u₁) := by
    intro u₂
    obtain ⟨y₁, _, hy₁⟩ := BDD.exists_match_of_reachable hb₂ hb₁ heq.symm (hreach₂ u₂)
    rcases BDD.robdd_match_node hb₂ hb₁ hy₁ with ⟨_, hcontra, _⟩ | ⟨_, u₁, hu₂, rfl, _, _, _⟩
    · cases hcontra
    · cases hu₂
      exact ⟨u₁, hy₁⟩
  let f : V₁ → V₂ := fun u₁ ↦ Classical.choose (hfwd u₁)
  let g : V₂ → V₁ := fun u₂ ↦ Classical.choose (hbwd u₂)
  have hf_spec : ∀ u₁, b₁.evalOrdered hb₁.ordered (.inl u₁) =
      b₂.evalOrdered hb₂.ordered (.inl (f u₁)) := fun u₁ ↦ Classical.choose_spec (hfwd u₁)
  have hg_spec : ∀ u₂, b₂.evalOrdered hb₂.ordered (.inl u₂) =
      b₁.evalOrdered hb₁.ordered (.inl (g u₂)) := fun u₂ ↦ Classical.choose_spec (hbwd u₂)
  have hfg : Function.RightInverse g f := by
    intro u₂
    have h := (hf_spec (g u₂)).symm.trans (hg_spec u₂).symm
    have hinj := BDD.evalOrdered_injective_of_isROBDD hb₂ h
    exact Sum.inl.inj hinj
  have hgf : Function.LeftInverse g f := by
    intro u₁
    have h := (hg_spec (f u₁)).symm.trans (hf_spec u₁).symm
    have hinj := BDD.evalOrdered_injective_of_isROBDD hb₁ h
    exact Sum.inl.inj hinj
  let eqv : V₁ ≃ V₂ := ⟨f, g, hgf, hfg⟩
  have heqv_apply : ∀ u₁, eqv u₁ = f u₁ := fun _ ↦ rfl
  have hmap_eval : ∀ x : V₁ ⊕ Bool,
      b₂.evalOrdered hb₂.ordered (Sum.map eqv id x) = b₁.evalOrdered hb₁.ordered x := by
    intro x
    cases x with
    | inr c =>
      funext a
      simp
    | inl u₁ => exact (hf_spec u₁).symm
  have hvar : ∀ u₁ : V₁, b₂.var (eqv u₁) = b₁.var u₁ := by
    intro u₁
    rcases BDD.robdd_match_node hb₁ hb₂ (hf_spec u₁) with
      ⟨_, hc, _⟩ | ⟨_, _, hu₁, hv₂, hveq, _, _⟩
    · cases hc
    · cases hu₁
      cases hv₂
      exact hveq.symm
  have hhigh : ∀ u₁ : V₁, b₂.high (eqv u₁) = Sum.map eqv id (b₁.high u₁) := by
    intro u₁
    rcases BDD.robdd_match_node hb₁ hb₂ (hf_spec u₁) with
      ⟨_, hc, _⟩ | ⟨_, _, hu₁, hv₂, _, hhi, _⟩
    · cases hc
    · cases hu₁
      cases hv₂
      apply BDD.evalOrdered_injective_of_isROBDD hb₂
      rw [hmap_eval, hhi, heqv_apply]
  have hlow : ∀ u₁ : V₁, b₂.low (eqv u₁) = Sum.map eqv id (b₁.low u₁) := by
    intro u₁
    rcases BDD.robdd_match_node hb₁ hb₂ (hf_spec u₁) with
      ⟨_, hc, _⟩ | ⟨_, _, hu₁, hv₂, _, _, hlo⟩
    · cases hc
    · cases hu₁
      cases hv₂
      apply BDD.evalOrdered_injective_of_isROBDD hb₂
      rw [hmap_eval, hlo, heqv_apply]
  have hroot : Sum.map eqv id r₁ = r₂ := by
    apply BDD.evalOrdered_injective_of_isROBDD hb₂
    rw [hmap_eval, heq]
  refine ⟨⟨eqv, hvar, hhigh, hlow, hroot⟩, fun e' ↦ ?_⟩
  ext u₁
  have h1 : b₂.evalOrdered hb₂.ordered (.inl (e'.vertexEquiv u₁)) =
      b₁.evalOrdered hb₁.ordered (.inl u₁) := by
    simpa using e'.evalOrdered_map hb₁.ordered hb₂.ordered (.inl u₁)
  have h2 := h1.trans (hf_spec u₁)
  exact Sum.inl.inj (BDD.evalOrdered_injective_of_isROBDD hb₂ h2)

/-! ### Constructive existence of a finite canonical ROBDD for every Boolean function -/

/-- A Boolean function is non-constant if it depends on at least one variable. -/
def IsNonConst {n : ℕ} (f : BooleanFunction n) : Prop :=
  ∃ i : Fin n, DependsOn f i

/-- The least variable on which a non-constant Boolean function depends. -/
noncomputable def minDepVar {n : ℕ} (f : BooleanFunction n) (hf : IsNonConst f) : Fin n := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, DependsOn f ⟨k, hk⟩ := by
    rcases hf with ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

private theorem dependsOn_minDepVar {n : ℕ} (f : BooleanFunction n) (hf : IsNonConst f) :
    DependsOn f (minDepVar f hf) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, DependsOn f ⟨k, hk⟩ := by
    rcases hf with ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  exact (Nat.find_spec hex).2

private theorem not_dependsOn_of_lt_minDepVar {n : ℕ} (f : BooleanFunction n) (hf : IsNonConst f)
    {j : Fin n} (hj : j < minDepVar f hf) : ¬DependsOn f j := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, DependsOn f ⟨k, hk⟩ := by
    rcases hf with ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  intro hdep
  have hle : Nat.find hex ≤ j.val := Nat.find_min' hex ⟨j.isLt, hdep⟩
  exact Nat.not_lt.mpr hle hj

private theorem not_dependsOn_cofactor_of_le_minDepVar {n : ℕ} (f : BooleanFunction n)
    (hf : IsNonConst f) (b : Bool) {j : Fin n} (hj : j ≤ minDepVar f hf) :
    ¬DependsOn (cofactor f (minDepVar f hf) b) j := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact not_dependsOn_cofactor f _ b
  · rw [not_dependsOn_iff]
    have hne : minDepVar f hf ≠ j := ne_of_gt hlt
    rw [cofactor_cofactor_comm f hne, cofactor_cofactor_comm f hne]
    have hnd := (not_dependsOn_iff f j).mp (not_dependsOn_of_lt_minDepVar f hf hlt)
    rw [hnd]

private theorem minDepVar_lt_cofactor {n : ℕ} (f : BooleanFunction n) (hf : IsNonConst f)
    (b : Bool) (hcf : IsNonConst (cofactor f (minDepVar f hf) b)) :
    minDepVar f hf < minDepVar (cofactor f (minDepVar f hf) b) hcf := by
  by_contra hle
  have hle' : minDepVar (cofactor f (minDepVar f hf) b) hcf ≤ minDepVar f hf :=
    not_lt.mp hle
  exact not_dependsOn_cofactor_of_le_minDepVar f hf b hle' (dependsOn_minDepVar _ hcf)

/-- Canonical child target of a non-constant Boolean function under Shannon expansion at its
least dependent variable. -/
private noncomputable def canonicalChild {n : ℕ} (f : BooleanFunction n) (hf : IsNonConst f)
    (b : Bool) : { g : BooleanFunction n // IsNonConst g } ⊕ Bool := by
  classical
  exact if hcf : IsNonConst (cofactor f (minDepVar f hf) b) then
    Sum.inl ⟨cofactor f (minDepVar f hf) b, hcf⟩
  else
    Sum.inr (cofactor f (minDepVar f hf) b (fun _ ↦ false))

/-- The universal canonical ROBDD whose internal vertices are all non-constant Boolean functions
on `n` variables. -/
noncomputable def universalROBDD (n : ℕ) : BDD n { g : BooleanFunction n // IsNonConst g } where
  high u := canonicalChild u.val u.property true
  low u := canonicalChild u.val u.property false
  var u := minDepVar u.val u.property

private theorem universalROBDD_isOrdered (n : ℕ) : (universalROBDD n).IsOrdered where
  high_lt u w h := by
    classical
    simp only [universalROBDD, canonicalChild] at h
    split_ifs at h with hcf
    cases h
    exact minDepVar_lt_cofactor u.val u.property true hcf
  low_lt u w h := by
    classical
    simp only [universalROBDD, canonicalChild] at h
    split_ifs at h with hcf
    cases h
    exact minDepVar_lt_cofactor u.val u.property false hcf

private theorem universalROBDD_evalOrdered (n : ℕ)
    (x : { g : BooleanFunction n // IsNonConst g } ⊕ Bool) :
    (universalROBDD n).evalOrdered (universalROBDD_isOrdered n) x =
      match x with
      | .inl u => u.val
      | .inr c => fun _ ↦ c := by
  suffices ∀ (k : ℕ) (y : { g : BooleanFunction n // IsNonConst g } ⊕ Bool),
      n - (universalROBDD n).nodeLevel y ≤ k →
      (universalROBDD n).evalOrdered (universalROBDD_isOrdered n) y =
        match y with | .inl u => u.val | .inr c => fun _ ↦ c from
    this n x (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp
    | inl u =>
      have hlt := ((universalROBDD n).var u).isLt
      rw [BDD.nodeLevel_inl] at hy
      omega
  | succ k ih =>
    intro y hy
    cases y with
    | inr c =>
      funext a
      simp
    | inl u =>
      classical
      have hhi_eval : (universalROBDD n).evalOrdered (universalROBDD_isOrdered n)
          ((universalROBDD n).high u) = cofactor u.val (minDepVar u.val u.property) true := by
        rw [ih _ (BDD.sub_nodeLevel_high_le (universalROBDD_isOrdered n) u hy)]
        simp only [universalROBDD, canonicalChild]
        split_ifs with hcf
        · rfl
        · funext a
          have hnd : ∀ i, ¬DependsOn (cofactor u.val (minDepVar u.val u.property) true) i :=
            fun i hi ↦ hcf ⟨i, hi⟩
          exact eq_const_of_forall_not_dependsOn hnd _ _
      have hlo_eval : (universalROBDD n).evalOrdered (universalROBDD_isOrdered n)
          ((universalROBDD n).low u) = cofactor u.val (minDepVar u.val u.property) false := by
        rw [ih _ (BDD.sub_nodeLevel_low_le (universalROBDD_isOrdered n) u hy)]
        simp only [universalROBDD, canonicalChild]
        split_ifs with hcf
        · rfl
        · funext a
          have hnd : ∀ i, ¬DependsOn (cofactor u.val (minDepVar u.val u.property) false) i :=
            fun i hi ↦ hcf ⟨i, hi⟩
          exact eq_const_of_forall_not_dependsOn hnd _ _
      rw [BDD.evalOrdered_inl_eq_iteOp, hhi_eval, hlo_eval]
      exact (shannon_iteOp u.val (minDepVar u.val u.property)).symm

/-- The universal canonical ROBDD is reduced and ordered. -/
theorem universalROBDD_isROBDD (n : ℕ) : (universalROBDD n).IsROBDD where
  ordered := universalROBDD_isOrdered n
  reduced :=
    { no_redundant := fun u heq ↦ by
        have h1 := congrArg ((universalROBDD n).evalOrdered (universalROBDD_isOrdered n)) heq
        have hhi : (universalROBDD n).evalOrdered (universalROBDD_isOrdered n)
            ((universalROBDD n).high u) = cofactor u.val (minDepVar u.val u.property) true := by
          rw [← BDD.cofactor_evalOrdered_inl_true, universalROBDD_evalOrdered]
          rfl
        have hlo : (universalROBDD n).evalOrdered (universalROBDD_isOrdered n)
            ((universalROBDD n).low u) = cofactor u.val (minDepVar u.val u.property) false := by
          rw [← BDD.cofactor_evalOrdered_inl_false, universalROBDD_evalOrdered]
          rfl
        rw [hhi, hlo] at h1
        have hnd : ¬DependsOn u.val (minDepVar u.val u.property) :=
          (not_dependsOn_iff _ _).mpr h1
        exact hnd (dependsOn_minDepVar u.val u.property)
      no_duplicate := fun u₁ u₂ hvar hhi hlo ↦ by
        apply Subtype.ext
        have h1 : (universalROBDD n).evalOrdered (universalROBDD_isOrdered n) (.inl u₁) =
            (universalROBDD n).evalOrdered (universalROBDD_isOrdered n) (.inl u₂) := by
          rw [BDD.evalOrdered_inl_eq_iteOp, BDD.evalOrdered_inl_eq_iteOp, hvar, hhi, hlo]
        simpa [universalROBDD_evalOrdered] using h1 }

private theorem restrictUnembed_root {n : ℕ} {V : Type*} (b : BDD n V) (r : V ⊕ Bool) :
    BDD.restrictUnembed (b.restrictReachableRoot r) = r := by
  cases r <;> rfl

/-- **Existence of a finite canonical ROBDD** (`main.tex:341-345`): every Boolean function
`f : BooleanFunction n` is represented by a finite reachable ROBDD. -/
theorem exists_canonical_robdd {n : ℕ} (f : BooleanFunction n) :
    ∃ (V : Type) (_ : Finite V) (b : BDD n V) (r : V ⊕ Bool) (hb : b.IsROBDD),
      b.AllReachableFrom r ∧ b.evalOrdered hb.ordered r = f := by
  classical
  let r₀ : { g : BooleanFunction n // IsNonConst g } ⊕ Bool :=
    if hf : IsNonConst f then .inl ⟨f, hf⟩ else .inr (f (fun _ ↦ false))
  let b := (universalROBDD n).restrictReachable r₀
  let r := (universalROBDD n).restrictReachableRoot r₀
  have hb : b.IsROBDD :=
    ⟨BDD.restrictReachable_isOrdered (universalROBDD_isOrdered n) r₀,
     BDD.restrictReachable_isReduced (universalROBDD_isROBDD n).reduced r₀⟩
  refine ⟨_, inferInstance, b, r, hb, BDD.restrictReachable_allReachable _ r₀, ?_⟩
  rw [BDD.restrictReachable_evalOrdered (universalROBDD_isOrdered n) r₀ r,
    restrictUnembed_root (universalROBDD n) r₀, universalROBDD_evalOrdered]
  dsimp only [r₀]
  split_ifs with hf
  · rfl
  · funext a
    have hnd : ∀ i, ¬DependsOn f i := fun i hi ↦ hf ⟨i, hi⟩
    exact eq_const_of_forall_not_dependsOn hnd _ _

/-! ### Arbitrary variable orderings (`main.tex:339, 341`) -/

/-- A BDD is an ROBDD with respect to a variable ordering permutation `π : Equiv.Perm (Fin n)`
when relabeling variables via `π.symm` yields a standard ROBDD. -/
def BDD.IsROBDDBy {n : ℕ} {V : Type*} (π : Equiv.Perm (Fin n)) (b : BDD n V) : Prop :=
  (BDD.mk b.high b.low (π.symm ∘ b.var)).IsROBDD

/-- Semantics of a BDD ordered by variable permutation `π`. -/
def BDD.evalOrderedBy {n : ℕ} {V : Type*} (π : Equiv.Perm (Fin n)) (b : BDD n V)
    (hb : b.IsROBDDBy π) (r : V ⊕ Bool) : BooleanFunction n :=
  fun a ↦ (BDD.mk b.high b.low (π.symm ∘ b.var)).evalOrdered hb.ordered r (a ∘ π)

private theorem reachable_map_var {n : ℕ} {V : Type*} (b : BDD n V) (f : Fin n → Fin n)
    {r y : V ⊕ Bool} (h : b.Reachable r y) :
    (BDD.mk b.high b.low (f ∘ b.var)).Reachable r y := by
  induction h with
  | refl => exact .refl _
  | stepHigh _ hhi ih => exact .stepHigh ih hhi
  | stepLow _ hlo ih => exact .stepLow ih hlo

/-- **Bryant's Canonicity Theorem for arbitrary variable orderings** (`main.tex:341`): for any
fixed variable ordering `π : Equiv.Perm (Fin n)`, two reachable ROBDDs computing the same Boolean
function are uniquely isomorphic. -/
theorem robdd_canonical_iso_by {n : ℕ} {V₁ V₂ : Type*} (π : Equiv.Perm (Fin n))
    {b₁ : BDD n V₁} {r₁ : V₁ ⊕ Bool} {b₂ : BDD n V₂} {r₂ : V₂ ⊕ Bool}
    (hb₁ : b₁.IsROBDDBy π) (hb₂ : b₂.IsROBDDBy π)
    (hreach₁ : b₁.AllReachableFrom r₁) (hreach₂ : b₂.AllReachableFrom r₂)
    (heq : b₁.evalOrderedBy π hb₁ r₁ = b₂.evalOrderedBy π hb₂ r₂) :
    ∃ e : RootedBDDIso b₁ r₁ b₂ r₂, ∀ e' : RootedBDDIso b₁ r₁ b₂ r₂, e' = e := by
  let b₁' : BDD n V₁ := ⟨b₁.high, b₁.low, π.symm ∘ b₁.var⟩
  let b₂' : BDD n V₂ := ⟨b₂.high, b₂.low, π.symm ∘ b₂.var⟩
  have heq' : b₁'.evalOrdered hb₁.ordered r₁ = b₂'.evalOrdered hb₂.ordered r₂ := by
    funext a
    have h := congrFun heq (a ∘ π.symm)
    have hcomp : (a ∘ π.symm) ∘ π = a := by
      funext i
      simp
    simpa [BDD.evalOrderedBy, b₁', b₂', hcomp] using h
  have hreach₁' : b₁'.AllReachableFrom r₁ := fun u ↦ reachable_map_var b₁ π.symm (hreach₁ u)
  have hreach₂' : b₂'.AllReachableFrom r₂ := fun u ↦ reachable_map_var b₂ π.symm (hreach₂ u)
  obtain ⟨e₀, he₀⟩ := robdd_canonical_iso hb₁ hb₂ hreach₁' hreach₂' heq'
  refine ⟨⟨e₀.vertexEquiv, fun u ↦ π.symm.injective (e₀.map_var u),
    e₀.map_high, e₀.map_low, e₀.map_root⟩, fun e' ↦ ?_⟩
  have hlift : (⟨e'.vertexEquiv, fun u ↦ congrArg π.symm (e'.map_var u),
      e'.map_high, e'.map_low, e'.map_root⟩ : RootedBDDIso b₁' r₁ b₂' r₂) = e₀ :=
    he₀ _
  ext u
  exact congrArg (fun iso ↦ iso.vertexEquiv u) hlift

/-! ### Non-degenerate concrete ROBDD witness (`x₀ ⊕ x₁`, 3 internal vertices) -/

/-- Concrete 3-vertex ROBDD computing `x₀ ⊕ x₁` on `n = 2` variables:
vertex `0` tests `x₀` with high child `1` (`¬x₁`) and low child `2` (`x₁`). -/
def xor2ROBDD : BDD 2 (Fin 3) where
  var
    | 0 => 0
    | 1 => 1
    | 2 => 1
  high
    | 0 => .inl 1
    | 1 => .inr false
    | 2 => .inr true
  low
    | 0 => .inl 2
    | 1 => .inr true
    | 2 => .inr false

/-- `xor2ROBDD` satisfies `IsROBDD`. -/
theorem xor2ROBDD_isROBDD : xor2ROBDD.IsROBDD where
  ordered :=
    { high_lt := fun u w h ↦ by
        fin_cases u <;> fin_cases w <;> simp_all [xor2ROBDD]
      low_lt := fun u w h ↦ by
        fin_cases u <;> fin_cases w <;> simp_all [xor2ROBDD] }
  reduced :=
    { no_redundant := fun u ↦ by fin_cases u <;> decide
      no_duplicate := fun u₁ u₂ hv hh hl ↦ by
        fin_cases u₁ <;> fin_cases u₂ <;> simp_all [xor2ROBDD] }

/-- Every internal vertex of `xor2ROBDD` is reachable from root `Sum.inl 0`. -/
theorem xor2ROBDD_allReachable : xor2ROBDD.AllReachableFrom (.inl 0) := by
  intro u
  fin_cases u
  · exact .refl _
  · exact .stepHigh (.refl _) rfl
  · exact .stepLow (.refl _) rfl

/-- `xor2ROBDD` computes `x₀ ⊕ x₁`. -/
theorem xor2ROBDD_eval :
    xor2ROBDD.evalOrdered xor2ROBDD_isROBDD.ordered (.inl 0) = bfXor (bfVar 0) (bfVar 1) := by
  funext a
  rw [BDD.evalOrdered_inl xor2ROBDD_isROBDD.ordered 0 a]
  have hv0 : xor2ROBDD.var 0 = 0 := rfl
  have hh0 : xor2ROBDD.high 0 = .inl 1 := rfl
  have hl0 : xor2ROBDD.low 0 = .inl 2 := rfl
  rw [hv0, hh0, hl0, bfXor_eval, bfVar_eval, bfVar_eval]
  cases ha0 : a 0
  · rw [Bool.cond_false, BDD.evalOrdered_inl xor2ROBDD_isROBDD.ordered 2 a]
    have hv2 : xor2ROBDD.var 2 = 1 := rfl
    have hh2 : xor2ROBDD.high 2 = .inr true := rfl
    have hl2 : xor2ROBDD.low 2 = .inr false := rfl
    rw [hv2, hh2, hl2, BDD.evalOrdered_inr, BDD.evalOrdered_inr]
    cases a 1 <;> rfl
  · rw [Bool.cond_true, BDD.evalOrdered_inl xor2ROBDD_isROBDD.ordered 1 a]
    have hv1 : xor2ROBDD.var 1 = 1 := rfl
    have hh1 : xor2ROBDD.high 1 = .inr false := rfl
    have hl1 : xor2ROBDD.low 1 = .inr true := rfl
    rw [hv1, hh1, hl1, BDD.evalOrdered_inr, BDD.evalOrdered_inr]
    cases a 1 <;> rfl

end Papers.arxiv_2305_00039
