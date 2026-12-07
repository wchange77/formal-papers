module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2203_11826.RPDS
public import Papers.arxiv_2203_11826.RegEquiv

import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Concrete `k`-RA Instances and High-Level 7-Register Automaton Compiler

Infrastructure for the unconditional proof of register automaton universality undecidability
(Neven, Schwentick, and Vianu 2004, Theorem 5.1, cited in `arXiv:2203.11826v1`, `main.tex:834-839`)
and Theorem 1 (`th:undecidable`, `main.tex:829-877`).

## Main definitions

* `Papers.arxiv_2203_11826.FinRAInstance`: concrete `Primcodable` representation of a finite
  `k`-RA universality instance `(A, q₀, θ₀)` over `D = ℕ`.
* `Papers.arxiv_2203_11826.RAUniversalityProblem`: universality decision predicate
  `∀ w : List ℕ, (q₀, θ₀, w) ∈ L(A)`.
* `Papers.arxiv_2203_11826.SymGuard`, `RegAction`, `HLRA`: high-level 7-register automaton
  with 5 fixed distinct marker registers `0..4` and 2 scratch registers `r₁, r₂`, together with
  exact compilation into `FinRAInstance`.

## Main results

* `Papers.arxiv_2203_11826.compileHLRA_language_iff`: exact semantic equivalence between a
  compiled `FinRAInstance` and its high-level 7-RA acceptance relation.
* `Papers.arxiv_2203_11826.primrec_compileHLRA`: primitive recursiveness of compiling a
  high-level 7-RA into `FinRAInstance`.
* `Papers.arxiv_2203_11826.list_eq_of_local_match`: combinatorial sequence-equality criterion
  underpinning the PCP-to-RA reduction.
-/

public section

namespace Papers.arxiv_2203_11826

/-! ### Concrete `Primcodable` encoding of `k`-RA universality instances -/

/-- Decode a list of class labels into an equivalence relation in `Φ_k`. Every `φ : RegEquivRel k`
arises this way (by listing the class indices of the `2k + 1` symbols in `X_k`). -/
@[expose] def regEquivOfLabels (k : ℕ) (labels : List ℕ) : RegEquivRel k :=
  RegEquivRel.ofClassFn (fun s : RegSym k => labels.getD (RegSym.equivFin k s).1 0)

/-- Relation predicate of `regEquivOfLabels`. -/
@[simp] theorem regEquivOfLabels_rel (k : ℕ) (labels : List ℕ) (a b : RegSym k) :
    (regEquivOfLabels k labels).rel a b =
      decide (labels.getD (RegSym.equivFin k a).1 0 = labels.getD (RegSym.equivFin k b).1 0) :=
  RegEquivRel.ofClassFn_rel _ a b

/-- Decode a list of class labels into an assignment equivalence relation in `Φ'_k`. -/
@[expose] def regAssignOfLabels (k : ℕ) (labels : List ℕ) : RegAssignRel k :=
  RegAssignRel.ofClassFn (fun i : Fin k => labels.getD i.1 0)

/-- Relation predicate of `regAssignOfLabels`. -/
@[simp] theorem regAssignOfLabels_rel (k : ℕ) (labels : List ℕ) (i j : Fin k) :
    (regAssignOfLabels k labels).rel i j = decide (labels.getD i.1 0 = labels.getD j.1 0) :=
  RegAssignRel.ofClassFn_rel _ i j

/-- Encode any `RegEquivRel k` into a label list `List ℕ` of length `2k + 1` such that
`regEquivOfLabels k (regEquivToLabels φ) = φ`. -/
def regEquivToLabels {k : ℕ} (φ : RegEquivRel k) : List ℕ :=
  (List.range (2 * k + 1)).map fun j =>
    if hj : j < 2 * k + 1 then
      let s := (RegSym.equivFin k).symm ⟨j, hj⟩
      ((List.range (2 * k + 1)).findIdx fun m =>
        if hm : m < 2 * k + 1 then φ.rel s ((RegSym.equivFin k).symm ⟨m, hm⟩) else false)
    else 0

/-- Concrete finite representation of a `k`-RA universality instance `(A, q₀, θ₀)` over `D = ℕ`
(`main.tex:836-839`). -/
@[ext]
structure FinRAInstance : Type where
  /-- Number of registers `k`. -/
  k : ℕ
  /-- Number of states `|Q|` (states are `Fin numStates`). -/
  numStates : ℕ
  /-- Initial state indices `I ⊆ Q`. -/
  initStates : List ℕ
  /-- Accepting conditions `(q, labels) ∈ ξ`. -/
  acceptConds : List (ℕ × List ℕ)
  /-- Pop transition rules `(src, labels, dst) ∈ δ`. -/
  rules : List (ℕ × List ℕ × ℕ)
  /-- Designated starting state `q₀`. -/
  startState : ℕ
  /-- Starting assignment `θ₀ : Fin k → ℕ` encoded as a list of length `k`. -/
  startAssign : List ℕ
  deriving DecidableEq

namespace FinRAInstance

/-- Tuple equivalence for deriving `Primcodable FinRAInstance`. -/
@[expose] def equivTuple :
    FinRAInstance ≃
      ℕ × ℕ × List ℕ × List (ℕ × List ℕ) × List (ℕ × List ℕ × ℕ) × ℕ × List ℕ where
  toFun a := (a.k, a.numStates, a.initStates, a.acceptConds, a.rules, a.startState, a.startAssign)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable FinRAInstance :=
  Primcodable.ofEquiv _ equivTuple

/-- The `k`-RA `A` denoted by a `FinRAInstance`. -/
@[expose] def toRA (inst : FinRAInstance) : RA inst.k (Fin inst.numStates) where
  init := { q | q.1 ∈ inst.initStates }
  accept := { p | ∃ l : List ℕ, (p.1.1, l) ∈ inst.acceptConds ∧ p.2 = regAssignOfLabels inst.k l }
  rules :=
    { r | ∃ l : List ℕ, (r.src.1, l, r.dst.1) ∈ inst.rules ∧ r.guard = regEquivOfLabels inst.k l }

/-- The starting assignment `θ₀ : Fin inst.k → ℕ` denoted by a `FinRAInstance`. -/
@[expose] def toStartAssign (inst : FinRAInstance) : Assignment inst.k ℕ :=
  fun i => inst.startAssign.getD i.1 0

/-- Register lookup of `FinRAInstance.toStartAssign`. -/
@[simp] theorem toStartAssign_apply (inst : FinRAInstance) (i : Fin inst.k) :
    inst.toStartAssign i = inst.startAssign.getD i.1 0 := by rfl

end FinRAInstance

/-- The universality problem for register automata (`main.tex:834-839`, [NSV04, Theorem 5.1]):
given a `k`-RA `A`, initial state `q₀`, and initial assignment `θ₀`, does `(q₀, θ₀, w) ∈ L(A)`
hold for every `w ∈ ℕ*`? -/
@[expose] def RAUniversalityProblem (inst : FinRAInstance) : Prop :=
  ∃ h : inst.startState < inst.numStates,
    ∀ w : List ℕ, (⟨⟨inst.startState, h⟩, inst.toStartAssign, w⟩ :
      RPDSConfig inst.k (Fin inst.numStates) ℕ) ∈ inst.toRA.language

/-! ### High-level 7-register automaton compiler -/

/-- Symbol guard on the popped data value `d` relative to the 7 registers
`(m₀, m₁, m₂, m₃, m₄, r₁, r₂)`. -/
inductive SymGuard : Type where
  /-- Match any data value `d`. -/
  | any : SymGuard
  /-- Require `d = θ i`. -/
  | eqReg (i : Fin 7) : SymGuard
  /-- Require `d ≠ θ i`. -/
  | neReg (i : Fin 7) : SymGuard
  /-- Require `d ∉ {θ 0, θ 1, θ 2, θ 3, θ 4}` (non-marker fresh ID). -/
  | nonMarker : SymGuard
  deriving DecidableEq

/-- Register update action for the two scratch registers `r₁` (register 5) and `r₂` (register 6),
always leaving the five marker registers `0..4` untouched. -/
inductive RegAction : Type where
  /-- Keep all 7 registers unchanged. -/
  | keep : RegAction
  /-- Load the popped data value `d` into `r₁` (register 5). -/
  | loadR1 : RegAction
  /-- Load the popped data value `d` into `r₂` (register 6). -/
  | loadR2 : RegAction
  deriving DecidableEq

/-- Marker-preserving register assignment with fixed markers `0, 1, 2, 3, 4` in registers `0..4`
and scratch registers `r₁, r₂` in registers `5, 6`. -/
@[expose] def mkAssign7 (r₁ r₂ : ℕ) : Assignment 7 ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => r₁
  | ⟨6, _⟩ => r₂

/-- Register `0` of `mkAssign7` holds `0`. -/
@[simp] theorem mkAssign7_zero (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 0 = 0 := by rfl

/-- Register `1` of `mkAssign7` holds `1`. -/
@[simp] theorem mkAssign7_one (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 1 = 1 := by rfl

/-- Register `2` of `mkAssign7` holds `2`. -/
@[simp] theorem mkAssign7_two (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 2 = 2 := by rfl

/-- Register `3` of `mkAssign7` holds `3`. -/
@[simp] theorem mkAssign7_three (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 3 = 3 := by rfl

/-- Register `4` of `mkAssign7` holds `4`. -/
@[simp] theorem mkAssign7_four (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 4 = 4 := by rfl

/-- Register `5` of `mkAssign7` holds `r₁`. -/
@[simp] theorem mkAssign7_five (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 5 = r₁ := by rfl

/-- Register `6` of `mkAssign7` holds `r₂`. -/
@[simp] theorem mkAssign7_six (r₁ r₂ : ℕ) : mkAssign7 r₁ r₂ 6 = r₂ := by rfl

/-- Register `i < 5` holds the fixed marker `i` under `mkAssign7`. -/
lemma mkAssign7_of_lt5 (r₁ r₂ : ℕ) (i : Fin 7) (hi : i.1 < 5) :
    mkAssign7 r₁ r₂ i = i.1 := by
  fin_cases i <;> (dsimp only at hi; first | rfl | omega)

/-- Evaluate a `SymGuard` on `(r₁, r₂, d)` with fixed markers `0..4`. -/
@[expose] def SymGuard.holds (g : SymGuard) (r₁ r₂ d : ℕ) : Prop :=
  match g with
  | .any => True
  | .eqReg i => d = mkAssign7 r₁ r₂ i
  | .neReg i => d ≠ mkAssign7 r₁ r₂ i
  | .nonMarker => 5 ≤ d

/-- `SymGuard.any` holds unconditionally. -/
@[simp] theorem SymGuard.holds_any (r₁ r₂ d : ℕ) : SymGuard.any.holds r₁ r₂ d ↔ True := Iff.rfl

/-- `SymGuard.eqReg i` tests equality with register `i`. -/
@[simp] theorem SymGuard.holds_eqReg (i : Fin 7) (r₁ r₂ d : ℕ) :
    (SymGuard.eqReg i).holds r₁ r₂ d ↔ d = mkAssign7 r₁ r₂ i := Iff.rfl

/-- `SymGuard.neReg i` tests inequality with register `i`. -/
@[simp] theorem SymGuard.holds_neReg (i : Fin 7) (r₁ r₂ d : ℕ) :
    (SymGuard.neReg i).holds r₁ r₂ d ↔ d ≠ mkAssign7 r₁ r₂ i := Iff.rfl

/-- `SymGuard.nonMarker` tests `5 ≤ d`. -/
@[simp] theorem SymGuard.holds_nonMarker (r₁ r₂ d : ℕ) :
    SymGuard.nonMarker.holds r₁ r₂ d ↔ 5 ≤ d := Iff.rfl

/-- Apply a `RegAction` to `(r₁, r₂)` upon reading `d`. -/
@[expose] def RegAction.apply (act : RegAction) (r₁ r₂ d : ℕ) : ℕ × ℕ :=
  match act with
  | .keep => (r₁, r₂)
  | .loadR1 => (d, r₂)
  | .loadR2 => (r₁, d)

/-- `RegAction.keep` leaves `(r₁, r₂)` unchanged. -/
@[simp] theorem RegAction.apply_keep (r₁ r₂ d : ℕ) :
    RegAction.keep.apply r₁ r₂ d = (r₁, r₂) := by rfl

/-- `RegAction.loadR1` loads `d` into `r₁`. -/
@[simp] theorem RegAction.apply_loadR1 (r₁ r₂ d : ℕ) :
    RegAction.loadR1.apply r₁ r₂ d = (d, r₂) := by rfl

/-- `RegAction.loadR2` loads `d` into `r₂`. -/
@[simp] theorem RegAction.apply_loadR2 (r₁ r₂ d : ℕ) :
    RegAction.loadR2.apply r₁ r₂ d = (r₁, d) := by rfl

/-- Check whether a class-label pattern `(c5, c6, cd)` satisfies `SymGuard`. -/
private def patternMatchesGuard (g : SymGuard) (c5 c6 cd : ℕ) : Bool :=
  let regClass : Fin 7 → ℕ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4
    | ⟨5, _⟩ => c5
    | ⟨6, _⟩ => c6
  match g with
  | .any => true
  | .eqReg i => decide (cd = regClass i)
  | .neReg i => decide (cd ≠ regClass i)
  | .nonMarker => decide (5 ≤ cd)

/-- Build the 15-element label list for `RegSym 7` from `(c5, c6, cd)` and `act`. -/
private def patternToLabels (act : RegAction) (c5 c6 cd : ℕ) : List ℕ :=
  let c5' := match act with | .loadR1 => cd | _ => c5
  let c6' := match act with | .loadR2 => cd | _ => c6
  [0, 1, 2, 3, 4, c5, c6, 0, 1, 2, 3, 4, c5', c6', cd]

/-- All `6 × 7 × 8 = 336` canonical class-label patterns `(c5, c6, cd)` with `0..4` pairwise
distinct, filtered by `g` and turned into `RegEquivRel 7` label lists for `act`. -/
def compileGuardAction (g : SymGuard) (act : RegAction) : List (List ℕ) :=
  (List.range 6).flatMap fun c5 =>
    (List.range 7).flatMap fun c6 =>
      (List.range 8).filterMap fun cd =>
        if patternMatchesGuard g c5 c6 cd then
          some (patternToLabels act c5 c6 cd)
        else none

/-- All `6 × 7 = 42` accepting assignment label lists for `Φ'_7` compatible with fixed distinct
markers `0..4`. -/
def acceptLabels7 : List (List ℕ) :=
  (List.range 6).flatMap fun c5 =>
    (List.range 7).map fun c6 =>
      [0, 1, 2, 3, 4, c5, c6]

private lemma classify_assign7 (r₁ r₂ : ℕ) :
    ∃ c5 ∈ List.range 6, ∃ c6 ∈ List.range 7,
      ∀ i j : Fin 7,
        ([0, 1, 2, 3, 4, c5, c6].getD i.1 0 = [0, 1, 2, 3, 4, c5, c6].getD j.1 0) ↔
          mkAssign7 r₁ r₂ i = mkAssign7 r₁ r₂ j := by
  let c5 : ℕ := if r₁ < 5 then r₁ else 5
  let c6 : ℕ := if r₂ < 5 then r₂ else if r₂ = r₁ then c5 else 6
  refine ⟨c5, List.mem_range.mpr (by dsimp [c5]; split_ifs <;> omega),
    c6, List.mem_range.mpr (by dsimp [c5, c6]; split_ifs <;> omega), ?_⟩
  have hval : ∀ i : Fin 7, [0, 1, 2, 3, 4, c5, c6].getD i.1 0 =
      let v := mkAssign7 r₁ r₂ i
      if v < 5 then v else if v = r₁ then 5 else 6 := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, mkAssign7, c5]
      split_ifs <;> omega
    · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, mkAssign7, c6, c5]
      split_ifs <;> omega
  have hsrc : ∀ i : Fin 7, mkAssign7 r₁ r₂ i < 5 ∨ mkAssign7 r₁ r₂ i = r₁ ∨
      mkAssign7 r₁ r₂ i = r₂ := by
    intro i
    fin_cases i <;> simp [mkAssign7]
  intro i j
  rw [hval i, hval j]
  constructor
  · intro heq
    have hi := hsrc i
    have hj := hsrc j
    dsimp only at heq
    split_ifs at heq <;> omega
  · intro h; rw [h]

private lemma exists_acceptLabels7_satisfies (r₁ r₂ : ℕ) :
    ∃ l ∈ acceptLabels7, (regAssignOfLabels 7 l).Satisfies (mkAssign7 r₁ r₂) := by
  obtain ⟨c5, hc5, c6, hc6, hiff⟩ := classify_assign7 r₁ r₂
  refine ⟨[0, 1, 2, 3, 4, c5, c6], ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨c5, hc5, List.mem_map.mpr ⟨c6, hc6, rfl⟩⟩
  · rw [RegAssignRel.satisfies_iff]
    intro i j
    simp only [regAssignOfLabels, RegAssignRel.ofClassFn_rel, decide_eq_true_eq]
    exact hiff i j

private lemma patternToLabels_getD_left (act : RegAction) (c5 c6 cd : ℕ) (i : Fin 7) :
    (patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 (.left i)).1 0 =
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
      | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 := by
  rw [RegSym.equivFin_left_val]
  fin_cases i <;> rfl

private lemma patternToLabels_getD_right (act : RegAction) (c5 c6 cd : ℕ) (i : Fin 7) :
    (patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 (.right i)).1 0 =
      match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
      | ⟨5, _⟩ => (match act with | .loadR1 => cd | _ => c5)
      | ⟨6, _⟩ => (match act with | .loadR2 => cd | _ => c6) := by
  rw [RegSym.equivFin_right_val]
  cases act <;> fin_cases i <;> rfl

private lemma patternToLabels_getD_top (act : RegAction) (c5 c6 cd : ℕ) :
    (patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 .top).1 0 = cd := by
  rw [RegSym.equivFin_top_val]
  cases act <;> rfl

/-- Exact specification of `compileGuardAction`: a transition guard `l ∈ compileGuardAction g act`
is satisfied by `(mkAssign7 r₁ r₂, d, θ')` iff `g.holds r₁ r₂ d` and
`θ' = mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2`. -/
theorem compileGuardAction_spec (g : SymGuard) (act : RegAction) (r₁ r₂ d : ℕ)
    (θ' : Assignment 7 ℕ) :
    (∃ l ∈ compileGuardAction g act, (regEquivOfLabels 7 l).Satisfies (mkAssign7 r₁ r₂) d θ') ↔
      g.holds r₁ r₂ d ∧ θ' = mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2 := by
  constructor
  · rintro ⟨l, hl, hsat⟩
    simp only [compileGuardAction, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq] at hl
    rcases hl with ⟨c5, hc5, c6, hc6, cd, hcd, hmatch, rfl⟩
    have hsat' := (RegEquivRel.satisfies_iff _ _ _ _).mp hsat
    have hθ'_eq : θ' = mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2 := by
      have hlr : ∀ (a b : RegSym 7),
          (patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 a).1 0 =
            (patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 b).1 0 →
          RegSym.eval (mkAssign7 r₁ r₂) d θ' a = RegSym.eval (mkAssign7 r₁ r₂) d θ' b := by
        intro a b heq
        refine (hsat' a b).mp ?_
        simp only [regEquivOfLabels, RegEquivRel.ofClassFn_rel, decide_eq_true_eq]
        exact heq
      funext i
      cases act <;> fin_cases i
      · exact (hlr (.left 0) (.right 0)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 1) (.right 1)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 2) (.right 2)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 3) (.right 3)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 4) (.right 4)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 5) (.right 5)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 6) (.right 6)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 0) (.right 0)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 1) (.right 1)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 2) (.right 2)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 3) (.right 3)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 4) (.right 4)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr .top (.right 5)
          (by rw [patternToLabels_getD_top, patternToLabels_getD_right])).symm
      · exact (hlr (.left 6) (.right 6)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 0) (.right 0)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 1) (.right 1)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 2) (.right 2)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 3) (.right 3)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 4) (.right 4)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr (.left 5) (.right 5)
          (by rw [patternToLabels_getD_left, patternToLabels_getD_right])).symm
      · exact (hlr .top (.right 6)
          (by rw [patternToLabels_getD_top, patternToLabels_getD_right])).symm
    refine ⟨?_, hθ'_eq⟩
    cases g with
    | any => trivial
    | eqReg i =>
      have hrel :
          (regEquivOfLabels 7 (patternToLabels act c5 c6 cd)).rel .top (.left i) = true := by
        simp only [regEquivOfLabels, RegEquivRel.ofClassFn_rel, decide_eq_true_eq,
          patternToLabels_getD_top, patternToLabels_getD_left]
        simpa [patternMatchesGuard] using hmatch
      exact (hsat' .top (.left i)).mp hrel
    | neReg i =>
      intro heq
      have hrel := (hsat' .top (.left i)).mpr heq
      simp only [regEquivOfLabels, RegEquivRel.ofClassFn_rel, decide_eq_true_eq,
        patternToLabels_getD_top, patternToLabels_getD_left] at hrel
      simp only [patternMatchesGuard, decide_eq_true_eq] at hmatch
      exact hmatch hrel
    | nonMarker =>
      dsimp only [SymGuard.holds]
      by_contra hlt
      have hd5 : d < 5 := by omega
      have hne : ∀ i : Fin 5, d ≠ i.1 := by
        intro i hi
        have hrel := (hsat' .top (.left ⟨i.1, by omega⟩)).mpr (by
          fin_cases i <;> simpa [mkAssign7] using hi)
        simp only [regEquivOfLabels, RegEquivRel.ofClassFn_rel, decide_eq_true_eq,
          patternToLabels_getD_top, patternToLabels_getD_left] at hrel
        simp only [patternMatchesGuard, decide_eq_true_eq] at hmatch
        fin_cases i <;> (dsimp only at hrel; omega)
      exact hne ⟨d, hd5⟩ rfl
  · rintro ⟨hholds, rfl⟩
    let c5 : ℕ := if r₁ < 5 then r₁ else 5
    let c6 : ℕ := if r₂ < 5 then r₂ else if r₂ = r₁ then c5 else 6
    let cd : ℕ := if d < 5 then d else if d = r₁ then c5 else if d = r₂ then c6 else 7
    have hc5 : c5 < 6 := by dsimp [c5]; split_ifs <;> omega
    have hc6 : c6 < 7 := by dsimp [c6]; dsimp [c5]; split_ifs <;> omega
    have hcd : cd < 8 := by dsimp [cd]; dsimp [c6]; dsimp [c5]; split_ifs <;> omega
    have hmatch : patternMatchesGuard g c5 c6 cd = true := by
      cases g with
      | any => rfl
      | eqReg i =>
        simp only [SymGuard.holds] at hholds
        simp only [patternMatchesGuard, decide_eq_true_eq]
        fin_cases i <;> (
          simp only [mkAssign7] at hholds
          dsimp only [cd]; dsimp only [c6]; dsimp only [c5]
          split_ifs <;> omega)
      | neReg i =>
        simp only [SymGuard.holds] at hholds
        simp only [patternMatchesGuard, decide_eq_true_eq]
        fin_cases i <;> (
          simp only [mkAssign7] at hholds
          dsimp only [cd]; dsimp only [c6]; dsimp only [c5]
          split_ifs <;> omega)
      | nonMarker =>
        simp only [SymGuard.holds] at hholds
        simp only [patternMatchesGuard, decide_eq_true_eq]
        dsimp only [cd]; dsimp only [c6]; dsimp only [c5]
        split_ifs <;> omega
    refine ⟨patternToLabels act c5 c6 cd, ?_, ?_⟩
    · simp only [compileGuardAction, List.mem_flatMap, List.mem_filterMap, List.mem_range,
        Option.ite_none_right_eq_some, Option.some.injEq]
      exact ⟨c5, hc5, c6, hc6, cd, hcd, hmatch, rfl⟩
    · rw [RegEquivRel.satisfies_iff]
      intro a b
      simp only [regEquivOfLabels, RegEquivRel.ofClassFn_rel, decide_eq_true_eq]
      have hval : ∀ s : RegSym 7,
          ((patternToLabels act c5 c6 cd).getD (RegSym.equivFin 7 s).1 0) =
            let v := RegSym.eval (mkAssign7 r₁ r₂) d
              (mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2) s
            if v < 5 then v else if v = r₁ then 5 else if v = r₂ then 6 else 7 := by
        intro s
        cases act <;> cases s with
        | left i =>
          rw [patternToLabels_getD_left]
          fin_cases i <;> (
            simp only [RegSym.eval_left, mkAssign7]
            try dsimp only [c6]
            try dsimp only [c5]
            first | rfl | (split_ifs <;> omega))
        | right i =>
          rw [patternToLabels_getD_right]
          fin_cases i <;> (
            simp only [RegSym.eval_right, mkAssign7, RegAction.apply]
            try dsimp only [cd]
            try dsimp only [c6]
            try dsimp only [c5]
            first | rfl | (split_ifs <;> omega))
        | top =>
          rw [patternToLabels_getD_top]
          simp only [RegSym.eval_top]
          dsimp only [cd]
          dsimp only [c6]; dsimp only [c5]
          split_ifs <;> omega
      rw [hval a, hval b]
      have hsrc : ∀ s : RegSym 7,
          let v := RegSym.eval (mkAssign7 r₁ r₂) d
            (mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2) s
          v < 5 ∨ v = r₁ ∨ v = r₂ ∨ v = d := by
        intro s
        cases act <;> cases s with
        | left i => fin_cases i <;> simp [mkAssign7]
        | right i => fin_cases i <;> simp [mkAssign7, RegAction.apply]
        | top => simp
      constructor
      · intro heq
        have ha := hsrc a
        have hb := hsrc b
        dsimp only at heq ha hb
        split_ifs at heq <;> omega
      · intro h; rw [h]

/-! ### High-level 7-register automaton (`HLRA`) and compilation to `FinRAInstance` -/

/-- A finite high-level 7-register automaton over states `Fin numStates` using 5 fixed marker
registers `0..4` and 2 scratch registers `r₁, r₂`. -/
structure HLRA : Type where
  /-- Number of control states. -/
  numStates : ℕ
  /-- Starting state `q₀` (`< numStates` in valid instances). -/
  startState : ℕ
  /-- Accepting state indices. -/
  acceptStates : List ℕ
  /-- High-level transitions `(src, guard, action, dst)`. -/
  edges : List (ℕ × SymGuard × RegAction × ℕ)

/-- High-level acceptance relation for an `HLRA` from `(q, r₁, r₂)` on word `w : List ℕ`. -/
@[expose] def HLRA.Accepts (H : HLRA) : ℕ → ℕ → ℕ → List ℕ → Prop
  | q, _, _, [] => q < H.numStates ∧ q ∈ H.acceptStates
  | q, r₁, r₂, d :: w =>
      q < H.numStates ∧
      ∃ (g : SymGuard) (act : RegAction) (q' : ℕ),
        (q, g, act, q') ∈ H.edges ∧ g.holds r₁ r₂ d ∧
        H.Accepts q' (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2 w

/-- Acceptance of the empty word in an `HLRA`. -/
theorem HLRA.accepts_nil_iff (H : HLRA) (q r₁ r₂ : ℕ) :
    H.Accepts q r₁ r₂ [] ↔ q < H.numStates ∧ q ∈ H.acceptStates :=
  by rfl

/-- Acceptance of a non-empty word `d :: w` in an `HLRA`. -/
theorem HLRA.accepts_cons_iff (H : HLRA) (q r₁ r₂ d : ℕ) (w : List ℕ) :
    H.Accepts q r₁ r₂ (d :: w) ↔
      q < H.numStates ∧
      ∃ (g : SymGuard) (act : RegAction) (q' : ℕ),
        (q, g, act, q') ∈ H.edges ∧ g.holds r₁ r₂ d ∧
        H.Accepts q' (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2 w :=
  by rfl

/-- Compile an `HLRA` into a concrete `FinRAInstance` with `k = 7` and `θ₀ = [0,1,2,3,4,0,0]`. -/
def HLRA.compile (H : HLRA) : FinRAInstance where
  k := 7
  numStates := H.numStates
  initStates := [H.startState]
  acceptConds := H.acceptStates.flatMap fun q => acceptLabels7.map fun l => (q, l)
  rules := H.edges.flatMap fun ⟨p, g, act, q⟩ =>
    (compileGuardAction g act).map fun l => (p, l, q)
  startState := H.startState
  startAssign := [0, 1, 2, 3, 4, 0, 0]

private lemma hlra_steps_iff (H : HLRA) :
    ∀ (w : List ℕ) (q : Fin H.numStates) (r₁ r₂ : ℕ),
      (∃ c', H.compile.toRA.Steps ⟨q, mkAssign7 r₁ r₂, w⟩ c' ∧ H.compile.toRA.Accepting c') ↔
        H.Accepts q.1 r₁ r₂ w := by
  intro w
  induction w with
  | nil =>
    intro q r₁ r₂
    constructor
    · rintro ⟨c', hsteps, hacc⟩
      have heq : c' = ⟨q, mkAssign7 r₁ r₂, []⟩ := by
        cases hsteps using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
          rcases (H.compile.toRA.step_iff _ _).mp hstep with ⟨_, _, _, _, _, _, _, h1, _⟩
          cases h1
      subst heq
      rcases (H.compile.toRA.accepting_iff _).mp hacc with ⟨_, ψ, hψ_mem, _⟩
      rcases hψ_mem with ⟨l, hl_mem, _⟩
      simp only [HLRA.compile, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hl_mem
      rcases hl_mem with ⟨q', hq', _, _, hqq', _⟩
      exact ⟨q.2, hqq' ▸ hq'⟩
    · rintro ⟨_, hq_acc⟩
      obtain ⟨l, hl, hsat⟩ := exists_acceptLabels7_satisfies r₁ r₂
      refine ⟨⟨q, mkAssign7 r₁ r₂, []⟩, Relation.ReflTransGen.refl,
        (H.compile.toRA.accepting_iff _).mpr ⟨rfl, regAssignOfLabels 7 l, ?_, hsat⟩⟩
      refine ⟨l, ?_, rfl⟩
      simp only [HLRA.compile, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨q.1, hq_acc, l, hl, rfl, rfl⟩
  | cons d w ih =>
    intro q r₁ r₂
    constructor
    · rintro ⟨c', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases (H.compile.toRA.accepting_iff _).mp hacc with ⟨hnil, _⟩
        cases hnil
      | @head a b hstep hrest =>
        rcases (H.compile.toRA.step_iff _ _).mp hstep with
          ⟨p, q', φ, θ, θ', d', u, h1, h2, hrule, hsat⟩
        cases h1
        subst h2
        rcases hrule with ⟨l, hl_mem, rfl⟩
        simp only [HLRA.compile, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hl_mem
        rcases hl_mem with ⟨⟨p', g, act, q''⟩, hedge, l', hl', hp', hl_eq, hq''⟩
        subst hl_eq
        have ⟨hholds, hθ'⟩ := (compileGuardAction_spec g act r₁ r₂ d θ').mp ⟨l', hl', hsat⟩
        subst hθ'
        have hsub := (ih q' (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2).mp ⟨c', hrest, hacc⟩
        refine ⟨q.2, g, act, q'.1, ?_, hholds, hsub⟩
        dsimp only at hp' hq''
        rwa [hp', hq''] at hedge
    · rintro ⟨_, g, act, q', hedge, hholds, hrest⟩
      have hq'lt : q' < H.numStates := by
        cases w with
        | nil => exact hrest.1
        | cons _ _ => exact hrest.1
      obtain ⟨c', hsteps, hacc⟩ :=
        (ih ⟨q', hq'lt⟩ (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2).mpr hrest
      obtain ⟨l, hl, hsat⟩ :=
        (compileGuardAction_spec g act r₁ r₂ d
          (mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2)).mpr ⟨hholds, rfl⟩
      have hstep : H.compile.toRA.Step ⟨q, mkAssign7 r₁ r₂, d :: w⟩
          ⟨⟨q', hq'lt⟩, mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2, w⟩ := by
        rw [H.compile.toRA.step_iff]
        refine ⟨q, ⟨q', hq'lt⟩, regEquivOfLabels 7 l, mkAssign7 r₁ r₂,
          mkAssign7 (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2, d, w, rfl, rfl, ?_, hsat⟩
        refine ⟨l, ?_, rfl⟩
        simp only [HLRA.compile, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        exact ⟨⟨q.1, g, act, q'⟩, hedge, l, hl, rfl, rfl, rfl⟩
      exact ⟨c', Relation.ReflTransGen.head hstep hsteps, hacc⟩

/-- Exact characterization of `RAUniversalityProblem H.compile` in terms of `H.Accepts`. -/
theorem HLRA.universality_compile_iff (H : HLRA) (hstart : H.startState < H.numStates) :
    RAUniversalityProblem H.compile ↔ ∀ w : List ℕ, H.Accepts H.startState 0 0 w := by
  have hassign : H.compile.toStartAssign = mkAssign7 0 0 := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨_, hall⟩ w
    have hw := hall w
    rw [FinRAInstance.toRA, RA.mem_language_iff] at hw
    obtain ⟨_, c', hsteps, hacc⟩ := hw
    rw [hassign] at hsteps
    exact (hlra_steps_iff H w ⟨H.startState, hstart⟩ 0 0).mp ⟨c', hsteps, hacc⟩
  · intro hall
    refine ⟨hstart, fun w => ?_⟩
    rw [RA.mem_language_iff]
    refine ⟨by change H.startState ∈ [H.startState]; simp, ?_⟩
    rw [hassign]
    exact (hlra_steps_iff H w ⟨H.startState, hstart⟩ 0 0).mpr (hall w)

/-! ### `Primcodable` and `Primrec` support for `HLRA.compile` -/

/-- `Primcodable` encoding of `SymGuard` as `Fin 16` via `ℕ`. -/
def SymGuard.toNat : SymGuard → ℕ
  | .any => 0
  | .eqReg i => 1 + i.1
  | .neReg i => 8 + i.1
  | .nonMarker => 15

/-- Inverse decoding `ℕ → SymGuard`. -/
def SymGuard.ofNat (n : ℕ) : SymGuard :=
  if n = 0 then .any
  else if h1 : n < 8 then .eqReg ⟨n - 1, by omega⟩
  else if h2 : n < 15 then .neReg ⟨n - 8, by omega⟩
  else .nonMarker

/-- `Equiv` between `SymGuard` and `Fin 16`. -/
def SymGuard.equivFin : SymGuard ≃ Fin 16 where
  toFun g := ⟨g.toNat, by cases g <;> simp [toNat] <;> omega⟩
  invFun n := SymGuard.ofNat n.1
  left_inv g := by
    cases g with
    | any => rfl
    | eqReg i => fin_cases i <;> rfl
    | neReg i => fin_cases i <;> rfl
    | nonMarker => rfl
  right_inv n := by
    fin_cases n <;> rfl

instance : Primcodable SymGuard := Primcodable.ofEquiv _ SymGuard.equivFin

/-- `Equiv` between `RegAction` and `Fin 3`. -/
def RegAction.equivFin : RegAction ≃ Fin 3 where
  toFun
    | .keep => 0
    | .loadR1 => 1
    | .loadR2 => 2
  invFun
    | ⟨0, _⟩ => .keep
    | ⟨1, _⟩ => .loadR1
    | ⟨2, _⟩ => .loadR2
  left_inv a := by cases a <;> rfl
  right_inv n := by fin_cases n <;> rfl

instance : Primcodable RegAction := Primcodable.ofEquiv _ RegAction.equivFin

/-- Tuple equivalence for `HLRA`. -/
@[expose] def HLRA.equivTuple :
    HLRA ≃ ℕ × ℕ × List ℕ × List (ℕ × SymGuard × RegAction × ℕ) where
  toFun H := (H.numStates, H.startState, H.acceptStates, H.edges)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable HLRA := Primcodable.ofEquiv _ HLRA.equivTuple

private lemma list_lookup_of_mem_nodup {β : Type*} :
    ∀ (l : List (ℕ × β)) (k : ℕ) (v : β),
      (k, v) ∈ l → (l.map Prod.fst).Nodup → List.lookup k l = some v := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro k v hmem hnodup
    rcases hd with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.lookup]
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨hk, hv⟩
      subst hk; subst hv; simp
    · have hne : (k == k') = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      rw [hne]
      exact ih k v htl hnodup.2

private lemma primrec_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    [Nonempty α] (f : α → β) : Primrec f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let a₀ : α := Classical.arbitrary α
  let tbl : List (ℕ × β) := (Finset.univ : Finset α).toList.map fun a => (Encodable.encode a, f a)
  have h1 : Primrec fun a : α => List.lookup (Encodable.encode a) tbl :=
    Primrec.listLookup.comp Primrec.encode (Primrec.const tbl)
  have hcomp : Primrec fun a : α => (List.lookup (Encodable.encode a) tbl).getD (f a₀) := by
    have hsnd : Primrec₂ (fun (_ : α) (b : β) => b) := Primrec.snd
    refine (Primrec.option_casesOn h1 (Primrec.const (f a₀)) hsnd).of_eq fun a => ?_
    cases List.lookup (Encodable.encode a) tbl <;> rfl
  refine hcomp.of_eq fun a => ?_
  have hmem : (Encodable.encode a, f a) ∈ tbl :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  have hnodup : (tbl.map Prod.fst).Nodup := by
    rw [List.map_map]
    exact (Finset.nodup_toList _).map (fun x y h => Encodable.encode_injective h)
  rw [list_lookup_of_mem_nodup tbl _ _ hmem hnodup]
  rfl

instance : Fintype SymGuard := Fintype.ofEquiv _ SymGuard.equivFin.symm
instance : Fintype RegAction := Fintype.ofEquiv _ RegAction.equivFin.symm

/-- Compiling an `HLRA` into a `FinRAInstance` is primitive recursive. -/
theorem primrec_compileHLRA : Primrec HLRA.compile := by
  have _ : Nonempty (SymGuard × RegAction) := ⟨(.any, .keep)⟩
  have hga : Primrec (fun p : SymGuard × RegAction => compileGuardAction p.1 p.2) :=
    primrec_of_finite _
  have hnum : Primrec (fun H : HLRA => H.numStates) :=
    Primrec.fst.comp (Primrec.of_equiv (e := HLRA.equivTuple))
  have hstart : Primrec (fun H : HLRA => H.startState) :=
    (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := HLRA.equivTuple))
  have hacc : Primrec (fun H : HLRA => H.acceptStates) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
      (Primrec.of_equiv (e := HLRA.equivTuple))
  have hedges : Primrec (fun H : HLRA => H.edges) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp
      (Primrec.of_equiv (e := HLRA.equivTuple))
  have haccConds : Primrec (fun H : HLRA => H.compile.acceptConds) :=
    Primrec.list_flatMap hacc
      (Primrec.list_map (Primrec.const acceptLabels7)
        (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hrules : Primrec (fun H : HLRA => H.compile.rules) :=
    Primrec.list_flatMap hedges <|
      Primrec.list_map
        (hga.comp (Primrec₂.pair.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec₂.pair.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec₂.pair.comp
            Primrec.snd
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
              (Primrec.snd.comp Primrec.fst))))))
  have htuple : Primrec (fun H : HLRA => FinRAInstance.equivTuple H.compile) :=
    Primrec₂.pair.comp (Primrec.const 7) <|
      Primrec₂.pair.comp hnum <|
        Primrec₂.pair.comp (Primrec.list_cons.comp hstart (Primrec.const [])) <|
          Primrec₂.pair.comp haccConds <|
            Primrec₂.pair.comp hrules <|
              Primrec₂.pair.comp hstart (Primrec.const [0, 1, 2, 3, 4, 0, 0])
  exact (Primrec.of_equiv_symm (e := FinRAInstance.equivTuple)).comp htuple

/-! ### Disjoint union of `HLRA` branches -/

/-- Shift all state indices of an `HLRA` by `offset`. -/
def HLRA.shift (offset : ℕ) (H : HLRA) : HLRA where
  numStates := offset + H.numStates
  startState := offset + H.startState
  acceptStates := H.acceptStates.map (offset + ·)
  edges := H.edges.map fun ⟨p, g, act, q⟩ => (offset + p, g, act, offset + q)

/-- Combine a list of `HLRA` branches into a single `HLRA` whose starting state `0` accepts `[]`
if `acceptNil = true` and on any nonempty word `d :: w` nondeterministically enters any branch's
start state via its outgoing transitions. -/
def HLRA.union (acceptNil : Bool) (branches : List HLRA) : HLRA :=
  let rec go (offset : ℕ) : List HLRA →
      ℕ × List ℕ × List (ℕ × SymGuard × RegAction × ℕ)
    | [] => (offset, if acceptNil then [0] else [], [])
    | B :: rest =>
      let (tot, accs, eds) := go (offset + B.numStates) rest
      let bAccs := B.acceptStates.map (offset + ·)
      let bEds := B.edges.map fun ⟨p, g, act, q⟩ => (offset + p, g, act, offset + q)
      let startEds := B.edges.filterMap fun ⟨p, g, act, q⟩ =>
        if p = B.startState ∧ p < B.numStates then some (0, g, act, offset + q) else none
      (tot, bAccs ++ accs, startEds ++ bEds ++ eds)
  let (tot, accs, eds) := go 1 branches
  ⟨tot, 0, accs, eds⟩

private lemma hlra_union_go_spec (acceptNil : Bool) (branches : List HLRA) :
    ∀ (offset : ℕ), 1 ≤ offset →
      let res := HLRA.union.go acceptNil offset branches
      offset ≤ res.1 ∧
      (∀ q ∈ res.2.1, q = 0 ∨ offset ≤ q) ∧
      (∀ e ∈ res.2.2, (e.1 = 0 ∨ offset ≤ e.1) ∧ offset ≤ e.2.2.2) := by
  induction branches with
  | nil =>
    intro offset _
    refine ⟨le_rfl, ?_, by simp [HLRA.union.go]⟩
    intro q hq
    cases acceptNil <;> simp_all [HLRA.union.go]
  | cons B rest ih =>
    intro offset hoff
    obtain ⟨htot, hacc, hed⟩ := ih (offset + B.numStates) (by omega)
    dsimp only [HLRA.union.go]
    refine ⟨by omega, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1
        exact Or.inr (by omega)
      · rcases hacc q h2 with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr (by omega)
    · intro e he
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at h1
          rcases h1 with ⟨⟨p, g, act, q⟩, _, _, rfl⟩
          exact ⟨Or.inl rfl, by dsimp only; omega⟩
        · obtain ⟨⟨p, g, act, q⟩, _, rfl⟩ := List.mem_map.mp h2
          exact ⟨Or.inr (by dsimp only; omega), by dsimp only; omega⟩
      · rcases hed e h3 with ⟨h1, h2⟩
        exact ⟨h1.imp id (fun h => by omega), by omega⟩

/-- Well-formedness of an `HLRA`: every accepting state and edge endpoint lies in
`Fin H.numStates`. -/
@[expose] def HLRA.WellFormed (H : HLRA) : Prop :=
  (∀ q ∈ H.acceptStates, q < H.numStates) ∧
  (∀ p g act q, (p, g, act, q) ∈ H.edges → p < H.numStates ∧ q < H.numStates)

/-- Primitive recursiveness of `HLRA.union acceptNil`. -/
theorem primrec_hlra_union (acceptNil : Bool) : Primrec (HLRA.union acceptNil) := by
  -- Express `HLRA.union.go` as a primitive recursive `list_rec` over `List HLRA`
  -- parameterized by `offset : ℕ`.
  have hnum : Primrec (fun H : HLRA => H.numStates) :=
    Primrec.fst.comp (Primrec.of_equiv (e := HLRA.equivTuple))
  have hstart : Primrec (fun H : HLRA => H.startState) :=
    (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := HLRA.equivTuple))
  have hacc : Primrec (fun H : HLRA => H.acceptStates) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
      (Primrec.of_equiv (e := HLRA.equivTuple))
  have hedges : Primrec (fun H : HLRA => H.edges) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp
      (Primrec.of_equiv (e := HLRA.equivTuple))
  -- Build a `foldl` accumulating `(offset, accs, eds)` from left to right!
  -- Actually `HLRA.union.go` is directly computed by `list_foldl` on `branches.reverse` or
  -- equivalently by computing `(offset_i, B_i)` first! Let's compute offsets directly:
  let stepOff : (ℕ × List (ℕ × HLRA)) → HLRA → (ℕ × List (ℕ × HLRA)) := fun st B =>
    (st.1 + B.numStates, (st.1, B) :: st.2)
  have hstepOff : Primrec₂ stepOff :=
    Primrec₂.pair.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (hnum.comp Primrec.snd))
      (Primrec.list_cons.comp
        (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst))
  let withOffsets : List HLRA → ℕ × List (ℕ × HLRA) := fun bs =>
    bs.foldl stepOff (1, [])
  have hfold_step : Primrec₂ (fun (_ : List HLRA) (p : (ℕ × List (ℕ × HLRA)) × HLRA) =>
      stepOff p.1 p.2) :=
    hstepOff.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hwithOff : Primrec withOffsets :=
    Primrec.list_foldl Primrec.id (Primrec.const (1, [])) hfold_step
  -- Express `go off bs` as a function of `withOffsets`:
  have hgo_eq : ∀ (bs : List HLRA) (off : ℕ) (acc : List (ℕ × HLRA)),
      let res := bs.foldl stepOff (off, acc)
      res.1 = (HLRA.union.go acceptNil off bs).1 ∧
      res.2 = (bs.foldl stepOff (off, [])).2 ++ acc := by
    intro bs
    induction bs with
    | nil => intro off acc; simp [HLRA.union.go]
    | cons B rest ih =>
      intro off acc
      simp only [List.foldl_cons, stepOff, HLRA.union.go]
      obtain ⟨h1, h2⟩ := ih (off + B.numStates) ((off, B) :: acc)
      obtain ⟨_, h3⟩ := ih (off + B.numStates) [(off, B)]
      refine ⟨h1, ?_⟩
      rw [h2, h3]
      simp [List.append_assoc]
  have hgo_lists : ∀ (bs : List HLRA) (off : ℕ),
      let pairs := (bs.foldl stepOff (off, [])).2.reverse
      (HLRA.union.go acceptNil off bs).2.1 =
        pairs.flatMap (fun p => p.2.acceptStates.map (p.1 + ·)) ++
          (if acceptNil then [0] else []) ∧
      (HLRA.union.go acceptNil off bs).2.2 =
        pairs.flatMap (fun p =>
          (p.2.edges.filterMap fun ⟨s, g, act, t⟩ =>
            if s = p.2.startState ∧ s < p.2.numStates then some (0, g, act, p.1 + t) else none) ++
          (p.2.edges.map fun ⟨s, g, act, t⟩ => (p.1 + s, g, act, p.1 + t))) := by
    intro bs
    induction bs with
    | nil => intro off; simp [HLRA.union.go]
    | cons B rest ih =>
      intro off
      have hpair : (List.foldl stepOff (off, []) (B :: rest)).2.reverse =
          (off, B) :: (List.foldl stepOff (off + B.numStates, []) rest).2.reverse := by
        simp only [List.foldl_cons, stepOff]
        rw [(hgo_eq rest (off + B.numStates) [(off, B)]).2, List.reverse_append]
        rfl
      obtain ⟨ha, he⟩ := ih (off + B.numStates)
      dsimp only [HLRA.union.go]
      rw [hpair, List.flatMap_cons, List.flatMap_cons, ha, he]
      exact ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩
  have hpairs : Primrec (fun bs : List HLRA => (withOffsets bs).2.reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp hwithOff)
  have htot : Primrec (fun bs : List HLRA => (withOffsets bs).1) :=
    Primrec.fst.comp hwithOff
  have hacc_all : Primrec (fun bs : List HLRA =>
      ((withOffsets bs).2.reverse.flatMap fun p => p.2.acceptStates.map (p.1 + ·)) ++
        (if acceptNil then [0] else [])) :=
    Primrec.list_append.comp
      (Primrec.list_flatMap hpairs
        (Primrec.list_map (hacc.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
      (Primrec.const (if acceptNil then [0] else []))
  have hstart_filter : Primrec (fun p : ℕ × HLRA =>
      p.2.edges.filterMap fun ⟨s, g, act, t⟩ =>
        if s = p.2.startState ∧ s < p.2.numStates then some (0, g, act, p.1 + t) else none) := by
    refine Primrec.listFilterMap (hedges.comp Primrec.snd) ?_
    have hcond : PrimrecPred fun x : (ℕ × HLRA) × (ℕ × SymGuard × RegAction × ℕ) =>
        x.2.1 = x.1.2.startState ∧ x.2.1 < x.1.2.numStates :=
      PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
          (hstart.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (hnum.comp (Primrec.snd.comp Primrec.fst)))
    have hval : Primrec fun x : (ℕ × HLRA) × (ℕ × SymGuard × RegAction × ℕ) =>
        some (0, x.2.2.1, x.2.2.2.1, x.1.1 + x.2.2.2.2) :=
      Primrec.option_some.comp <|
        Primrec₂.pair.comp (Primrec.const 0) <|
          Primrec₂.pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
            Primrec₂.pair.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) <|
              Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec.ite hcond hval (Primrec.const none)
  have hshift_edges : Primrec (fun p : ℕ × HLRA =>
      p.2.edges.map fun ⟨s, g, act, t⟩ => (p.1 + s, g, act, p.1 + t)) :=
    Primrec.list_map (hedges.comp Primrec.snd) <|
      Primrec₂.pair.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) <|
        Primrec₂.pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
          Primrec₂.pair.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) <|
            Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hed_all : Primrec (fun bs : List HLRA =>
      (withOffsets bs).2.reverse.flatMap fun p =>
        (p.2.edges.filterMap fun ⟨s, g, act, t⟩ =>
          if s = p.2.startState ∧ s < p.2.numStates then some (0, g, act, p.1 + t) else none) ++
        (p.2.edges.map fun ⟨s, g, act, t⟩ => (p.1 + s, g, act, p.1 + t))) :=
    Primrec.list_flatMap hpairs
      (Primrec.list_append.comp (hstart_filter.comp Primrec.snd) (hshift_edges.comp Primrec.snd))
  have hres : Primrec fun bs : List HLRA =>
      HLRA.equivTuple.symm ((withOffsets bs).1, 0,
        ((withOffsets bs).2.reverse.flatMap fun p => p.2.acceptStates.map (p.1 + ·)) ++
          (if acceptNil then [0] else []),
        (withOffsets bs).2.reverse.flatMap fun p =>
          (p.2.edges.filterMap fun ⟨s, g, act, t⟩ =>
            if s = p.2.startState ∧ s < p.2.numStates then some (0, g, act, p.1 + t) else none) ++
          (p.2.edges.map fun ⟨s, g, act, t⟩ => (p.1 + s, g, act, p.1 + t))) :=
    (Primrec.of_equiv_symm (e := HLRA.equivTuple)).comp <|
      Primrec₂.pair.comp htot <|
        Primrec₂.pair.comp (Primrec.const 0) <|
          Primrec₂.pair.comp hacc_all hed_all
  refine hres.of_eq fun bs => ?_
  have ht := (hgo_eq bs 1 []).1
  obtain ⟨ha, he⟩ := hgo_lists bs 1
  change (⟨(withOffsets bs).1, 0, _, _⟩ : HLRA) = HLRA.union acceptNil bs
  simp only [HLRA.union, withOffsets]
  rw [ht, ← ha, ← he]

/-- `HLRA.union` always has `startState = 0`. -/
theorem HLRA.union_startState (acceptNil : Bool) (branches : List HLRA) :
    (HLRA.union acceptNil branches).startState = 0 := by
  rfl

/-- `HLRA.union` always has `0 < numStates`. -/
theorem HLRA.union_start_lt (acceptNil : Bool) (branches : List HLRA) :
    0 < (HLRA.union acceptNil branches).numStates := by
  have h := (hlra_union_go_spec acceptNil branches 1 le_rfl).1
  dsimp only [HLRA.union] at *
  omega

/-- Direct characterization of `HLRA.union`: on a nonempty word `d :: w`, the union accepts from
state `0` iff some branch `B ∈ branches` accepts `d :: w` from `B.startState`; on `[]`, it accepts
iff `acceptNil = true`. -/
theorem HLRA.union_accepts_iff (acceptNil : Bool) (branches : List HLRA)
    (hwf : ∀ B ∈ branches, B.WellFormed) :
    ∀ w : List ℕ,
      (HLRA.union acceptNil branches).Accepts 0 0 0 w ↔
        (w = [] ∧ acceptNil = true) ∨ (w ≠ [] ∧ ∃ B ∈ branches, B.Accepts B.startState 0 0 w) := by
  set U := HLRA.union acceptNil branches
  have hpos : 0 < U.numStates := HLRA.union_start_lt acceptNil branches
  have hslice : ∀ (bs : List HLRA) (off : ℕ), 1 ≤ off →
      (∀ B ∈ bs, B.WellFormed) →
      (∀ q, off ≤ q → (q ∈ U.acceptStates ↔ q ∈ (HLRA.union.go acceptNil off bs).2.1)) →
      (∀ p g act q, off ≤ p →
        ((p, g, act, q) ∈ U.edges ↔ (p, g, act, q) ∈ (HLRA.union.go acceptNil off bs).2.2)) →
      (HLRA.union.go acceptNil off bs).1 ≤ U.numStates →
      ∀ (d : ℕ) (w' : List ℕ) (r₁ r₂ : ℕ),
        (∃ g act q', (0, g, act, q') ∈ (HLRA.union.go acceptNil off bs).2.2 ∧
          g.holds r₁ r₂ d ∧ U.Accepts q' (act.apply r₁ r₂ d).1 (act.apply r₁ r₂ d).2 w') ↔
        ∃ B ∈ bs, B.Accepts B.startState r₁ r₂ (d :: w') := by
    intro bs
    induction bs with
    | nil =>
      intro off _ _ _ _ _ d w' r₁ r₂
      simp [HLRA.union.go]
    | cons B rest ih =>
      intro off hoff hwf_bs hacc_sub hed_sub htot_le d w' r₁ r₂
      have hB_wf : B.WellFormed := hwf_bs B List.mem_cons_self
      have hrest_wf : ∀ B' ∈ rest, B'.WellFormed :=
        fun B' hB' => hwf_bs B' (List.mem_cons_of_mem _ hB')
      have hrest_spec := hlra_union_go_spec acceptNil rest (off + B.numStates) (by omega)
      have hB_in : ∀ (v : List ℕ) (q : ℕ) (a b : ℕ), q < B.numStates →
          (U.Accepts (off + q) a b v ↔ B.Accepts q a b v) := by
        intro v
        induction v with
        | nil =>
          intro q a b hqlt
          simp only [HLRA.Accepts]
          have hqU : off + q < U.numStates := by
            have := hrest_spec.1
            dsimp only [HLRA.union.go] at htot_le
            omega
          rw [hacc_sub (off + q) (by omega)]
          dsimp only [HLRA.union.go]
          constructor
          · rintro ⟨_, hmem⟩
            refine ⟨hqlt, ?_⟩
            rcases List.mem_append.mp hmem with h1 | h2
            · obtain ⟨x, hx, heq⟩ := List.mem_map.mp h1
              have : x = q := by omega
              rwa [← this]
            · rcases hrest_spec.2.1 (off + q) h2 with h0 | hge <;> omega
          · rintro ⟨_, hmem⟩
            exact ⟨hqU, List.mem_append_left _ (List.mem_map.mpr ⟨q, hmem, rfl⟩)⟩
        | cons x xs ihv =>
          intro q a b hqlt
          simp only [HLRA.Accepts]
          have hqU : off + q < U.numStates := by
            have := hrest_spec.1
            dsimp only [HLRA.union.go] at htot_le
            omega
          constructor
          · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
            have hedge' := (hed_sub (off + q) g act q' (by omega)).mp hedge
            dsimp only [HLRA.union.go] at hedge'
            rcases List.mem_append.mp hedge' with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
                  Option.some.injEq, Prod.mk.injEq] at h1
                rcases h1 with ⟨_, _, _, h0, _⟩
                omega
              · obtain ⟨⟨p0, g0, act0, q0⟩, hmem0, heq0⟩ := List.mem_map.mp h2
                rcases Prod.mk.inj heq0 with ⟨hp0, hrest0⟩
                rcases Prod.mk.inj hrest0 with ⟨hg0, hrest1⟩
                rcases Prod.mk.inj hrest1 with ⟨hact0, hq0⟩
                have hpq : p0 = q := by omega
                subst hpq; subst hg0; subst hact0; subst hq0
                exact ⟨hqlt, g0, act0, q0, hmem0, hholds,
                  (ihv q0 _ _ (hB_wf.2 _ _ _ _ hmem0).2).mp htail⟩
            · rcases hrest_spec.2.2 _ h3 with ⟨h0 | hge, _⟩ <;> omega
          · rintro ⟨_, g, act, q', hedge, hholds, htail⟩
            refine ⟨hqU, g, act, off + q', ?_, hholds,
              (ihv q' _ _ (hB_wf.2 _ _ _ _ hedge).2).mpr htail⟩
            rw [hed_sub (off + q) g act (off + q') (by omega)]
            dsimp only [HLRA.union.go]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨⟨q, g, act, q'⟩, hedge, rfl⟩))
      have hacc_rest : ∀ q, off + B.numStates ≤ q →
          (q ∈ U.acceptStates ↔ q ∈ (HLRA.union.go acceptNil (off + B.numStates) rest).2.1) := by
        intro q hq
        rw [hacc_sub q (by omega)]
        dsimp only [HLRA.union.go]
        constructor
        · intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨x, hx, heq⟩ := List.mem_map.mp h1
            have := hB_wf.1 x hx
            omega
          · exact h2
        · intro hm; exact List.mem_append_right _ hm
      have hed_rest : ∀ p g act q, off + B.numStates ≤ p →
          ((p, g, act, q) ∈ U.edges ↔
            (p, g, act, q) ∈ (HLRA.union.go acceptNil (off + B.numStates) rest).2.2) := by
        intro p g act q hp
        rw [hed_sub p g act q (by omega)]
        dsimp only [HLRA.union.go]
        constructor
        · intro hm
          rcases List.mem_append.mp hm with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
                Option.some.injEq, Prod.mk.injEq] at h1
              rcases h1 with ⟨_, _, _, h0, _⟩
              omega
            · obtain ⟨⟨p0, _, _, _⟩, hmem0, heq0⟩ := List.mem_map.mp h2
              have hp0 := (Prod.mk.inj heq0).1
              have := (hB_wf.2 _ _ _ _ hmem0).1
              omega
          · exact h3
        · intro hm; exact List.mem_append_right _ hm
      have hih := ih (off + B.numStates) (by omega) hrest_wf hacc_rest hed_rest htot_le d w' r₁ r₂
      dsimp only [HLRA.union.go]
      constructor
      · rintro ⟨g, act, q', hedge, hholds, htail⟩
        rcases List.mem_append.mp hedge with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
              Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨⟨p0, g0, act0, q0⟩, hmem0, ⟨hp0, hp0lt⟩, _, hg0, hact0, hq0⟩
            subst hp0; subst hg0; subst hact0; subst hq0
            refine ⟨B, List.mem_cons_self, hp0lt, g0, act0, q0, hmem0, hholds, ?_⟩
            exact (hB_in w' q0 _ _ (hB_wf.2 _ _ _ _ hmem0).2).mp htail
          · obtain ⟨⟨p0, _, _, _⟩, _, heq0⟩ := List.mem_map.mp h2
            have := (Prod.mk.inj heq0).1
            omega
        · obtain ⟨B', hB', hacc'⟩ := hih.mp ⟨g, act, q', h3, hholds, htail⟩
          exact ⟨B', List.mem_cons_of_mem _ hB', hacc'⟩
      · rintro ⟨B', hB', hacc'⟩
        rcases List.mem_cons.mp hB' with rfl | hrest'
        · rcases hacc' with ⟨hstart_lt, g, act, q0, hmem0, hholds, htail⟩
          refine ⟨g, act, off + q0, ?_, hholds,
            (hB_in w' q0 _ _ (hB_wf.2 _ _ _ _ hmem0).2).mpr htail⟩
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
          exact ⟨⟨B'.startState, g, act, q0⟩, hmem0, ⟨rfl, hstart_lt⟩, rfl⟩
        · obtain ⟨g, act, q', h3, hholds, htail⟩ := hih.mpr ⟨B', hrest', hacc'⟩
          exact ⟨g, act, q', List.mem_append_right _ h3, hholds, htail⟩
  intro w
  cases w with
  | nil =>
    simp only [HLRA.Accepts, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    have hzero_iff : ∀ (bs : List HLRA) (off : ℕ), 1 ≤ off →
        (0 ∈ (HLRA.union.go acceptNil off bs).2.1 ↔ acceptNil = true) := by
      intro bs
      induction bs with
      | nil =>
        intro off _
        cases acceptNil <;> simp [HLRA.union.go]
      | cons B rest ih =>
        intro off hoff
        dsimp only [HLRA.union.go]
        rw [List.mem_append, ih (off + B.numStates) (by omega)]
        constructor
        · rintro (h1 | h2)
          · obtain ⟨x, _, heq⟩ := List.mem_map.mp h1
            omega
          · exact h2
        · exact Or.inr
    exact ⟨fun ⟨_, hm⟩ => (hzero_iff branches 1 le_rfl).mp hm,
      fun h => ⟨hpos, (hzero_iff branches 1 le_rfl).mpr h⟩⟩
  | cons d w' =>
    simp only [HLRA.Accepts, reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have h := hslice branches 1 le_rfl hwf (fun _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)
      le_rfl d w' 0 0
    exact ⟨fun ⟨_, hex⟩ => h.mp hex, fun hex => ⟨hpos, h.mpr hex⟩⟩

/-! ### Combinatorial sequence-equality criterion (`E0`–`E5` + label matching) -/

/-- `Adjacent x y l` holds when `x` immediately precedes `y` at some position in `l`. -/
@[expose] def Adjacent {α : Type*} (x y : α) (l : List α) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < l.length, l[i] = x ∧ l[i + 1] = y

/-- Characterization of `Adjacent`. -/
theorem adjacent_iff {α : Type*} (x y : α) (l : List α) :
    Adjacent x y l ↔ ∃ i : ℕ, ∃ h : i + 1 < l.length, l[i] = x ∧ l[i + 1] = y :=
  Iff.rfl

/-- Combinatorial sequence-equality criterion: if two lists `l₁, l₂ : List α` are both
duplicate-free, share the same emptiness status, first element, last element, and every adjacent
pair in `l₁` also appears adjacently in `l₂`, then `l₁ = l₂`. -/
theorem list_eq_of_local_match {α : Type*} {l₁ l₂ : List α}
    (hEmpty : l₁ = [] ↔ l₂ = [])
    (hNodup₂ : l₂.Nodup)
    (hHead : ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁.head h₁ = l₂.head h₂)
    (hLast : ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁.getLast h₁ = l₂.getLast h₂)
    (hAdj : ∀ x y, Adjacent x y l₁ → Adjacent x y l₂) :
    l₁ = l₂ := by
  by_cases h1 : l₁ = []
  · rw [h1, hEmpty.mp h1]
  · have h2 : l₂ ≠ [] := fun hc => h1 (hEmpty.mpr hc)
    have hstep : ∀ i (hi : i < l₁.length), ∃ hi₂ : i < l₂.length, l₁[i] = l₂[i] := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hpos₂ : 0 < l₂.length := List.length_pos_iff.mpr h2
        refine ⟨hpos₂, ?_⟩
        simpa [List.head_eq_getElem_zero] using hHead h1 h2
      | succ n ih =>
        intro hi
        obtain ⟨hn₂, heq_n⟩ := ih (by omega)
        have hadj₁ : Adjacent l₁[n] l₁[n + 1] l₁ := ⟨n, hi, rfl, rfl⟩
        obtain ⟨u, hu, hlu, hlu1⟩ := hAdj _ _ hadj₁
        have hun : u = n := by
          have hval : l₂[u] = l₂[n] := hlu.trans heq_n
          have hnodup := List.nodup_iff_injective_getElem.mp hNodup₂
          exact congrArg Fin.val (@hnodup ⟨u, by omega⟩ ⟨n, hn₂⟩ hval)
        subst hun
        exact ⟨hu, hlu1.symm⟩
    have hlen_pos₁ : 0 < l₁.length := List.length_pos_iff.mpr h1
    have hlen_pos₂ : 0 < l₂.length := List.length_pos_iff.mpr h2
    obtain ⟨hlast_lt₂, hlast_eq⟩ := hstep (l₁.length - 1) (by omega)
    have hlen_eq : l₁.length = l₂.length := by
      have hgl : l₁[l₁.length - 1] = l₂[l₂.length - 1] := by
        simpa [List.getLast_eq_getElem] using hLast h1 h2
      have heq_idx : l₂[l₁.length - 1] = l₂[l₂.length - 1] := hlast_eq.symm.trans hgl
      have hnodup := List.nodup_iff_injective_getElem.mp hNodup₂
      have heq_len : l₁.length - 1 = l₂.length - 1 :=
        congrArg Fin.val (@hnodup ⟨l₁.length - 1, hlast_lt₂⟩ ⟨l₂.length - 1, by omega⟩ heq_idx)
      omega
    exact List.ext_getElem hlen_eq fun i hi₁ _ => (hstep i hi₁).2

/-- Lifting `List α` equality to `List (α × β)` equality when no shared key carries distinct
tags across the two lists. -/
theorem list_pair_eq_of_fst_eq {α β : Type*} {l₁ l₂ : List (α × β)}
    (hfst : l₁.map Prod.fst = l₂.map Prod.fst)
    (htag : ∀ a b₁ b₂, (a, b₁) ∈ l₁ → (a, b₂) ∈ l₂ → b₁ = b₂) :
    l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    simpa using congrArg List.length hfst
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hf : l₁[i].1 = l₂[i].1 := by
    have := congrArg (fun l => l[i]?) hfst
    simpa [List.getElem?_eq_getElem, hi₁, hi₂] using this
  have hmem₁ : (l₁[i].1, l₁[i].2) ∈ l₁ := by simp
  have hmem₂ : (l₁[i].1, l₂[i].2) ∈ l₂ := by rw [hf]; simp
  exact Prod.ext hf (htag _ _ _ hmem₁ hmem₂)

end Papers.arxiv_2203_11826
