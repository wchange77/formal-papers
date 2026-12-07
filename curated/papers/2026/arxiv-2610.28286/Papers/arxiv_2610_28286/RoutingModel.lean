module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Robot Grid Routing Model, Audit Error Identity, and Factor Structure

Formalizes the multi-agent pathfinding (MAPF) routing model, 48-tick route legality and delivery
cost, vertex and edge-swap conflict counts, the exact audit error identity, the uniform `86400`
error bound, and the 3-color pairwise factor decomposition (`sec:main-routing`,
`app:routing-task`, `appendices/routing-results.tex`) of Ilin and Richtárik, *"Local Work, Global
Progress: A Convergence Theory of AI Agent Collaboration"* (`arXiv:2610.28286v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Coord`, `MoveCmd`, `stepCoord`, `routeTrace`, `isLegalRoute`, `firstArrival`, `gridDist`,
  `deliveryCost`: `16 × 16` grid MAPF dynamics, BFS shortest distance, and delivery cost.
- `vertexConflicts`, `swapConflicts`, `pairConflicts`, `pairConflicts_le_48`: pairwise collision
  counts and the `48`-event upper bound for distinct robot starts.
- `inline_collision_example`: 2-robot collision example (`104` vs. `5`,
  `figures/routing-inline-collision.pdf`).
- `flattenPlan`, `routingLoss`, `routingLocal`, `routingImplCorrection`, `missingConflicts`:
  9-robot global loss (`eq:routing-objective`), 3-robot local objective
  (`eq:routing-local-main`), implemented correction (`eq:routing-correction-main`), and
  undiscovered external conflicts.
- `routing_audit_error_eq`, `routing_uniform_error_bound_86400`: exact correction-error identity
  (`eq:routing-audit-error`) and deterministic `86400` bound.
- `isFactorDecomp_routingLoss`: pairwise factor decomposition and `3`-colorability of `routingLoss`.

## Source correspondence

- `sec:main-routing`, `figures/routing-inline-collision.pdf`
- `appendices/routing-task.tex`, `appendices/routing-results.tex` (lines 180–194)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28286

/-! ### 1. Grid Kinematics, BFS Distance, Delivery Cost, and Pairwise Conflicts -/

section RoutingKinematics

/-- Cell coordinate `(x, y) ∈ {0, ..., 15}^2` (`x` rightward, `y` downward). -/
abbrev Coord := Fin 16 × Fin 16

/-- Five discrete single-tick robot commands (`sec:main-routing`). -/
inductive MoveCmd | up | down | left | right | wait deriving DecidableEq, Repr

/-- Single-step coordinate transition respecting the `16 × 16` grid boundary. -/
@[expose] def stepCoord (p : Coord) (c : MoveCmd) : Option Coord :=
  match c with
  | .up => if _ : 0 < p.2.1 then some (p.1, ⟨p.2.1 - 1, by omega⟩) else none
  | .down => if _ : p.2.1 + 1 < 16 then some (p.1, ⟨p.2.1 + 1, by omega⟩) else none
  | .left => if _ : 0 < p.1.1 then some (⟨p.1.1 - 1, by omega⟩, p.2) else none
  | .right => if _ : p.1.1 + 1 < 16 then some (⟨p.1.1 + 1, by omega⟩, p.2) else none
  | .wait => some p

/-- Definitional expansion of `stepCoord p .up`. -/
theorem stepCoord_up (p : Coord) :
    stepCoord p .up = if _ : 0 < p.2.1 then some (p.1, ⟨p.2.1 - 1, by omega⟩) else none := by
  rfl

/-- Definitional expansion of `stepCoord p .down`. -/
theorem stepCoord_down (p : Coord) :
    stepCoord p .down =
      if _ : p.2.1 + 1 < 16 then some (p.1, ⟨p.2.1 + 1, by omega⟩) else none := by rfl

/-- Definitional expansion of `stepCoord p .left`. -/
theorem stepCoord_left (p : Coord) :
    stepCoord p .left = if _ : 0 < p.1.1 then some (⟨p.1.1 - 1, by omega⟩, p.2) else none := by
  rfl

/-- Definitional expansion of `stepCoord p .right`. -/
theorem stepCoord_right (p : Coord) :
    stepCoord p .right =
      if _ : p.1.1 + 1 < 16 then some (⟨p.1.1 + 1, by omega⟩, p.2) else none := by rfl

/-- Definitional expansion of `stepCoord p .wait`. -/
theorem stepCoord_wait (p : Coord) : stepCoord p .wait = some p := by rfl

/-- Position of a robot starting at `p` after executing `t` steps of `cmds`. -/
@[expose] def evalRouteNat (p : Coord) (cmds : List MoveCmd) : ℕ → Coord
  | 0 => p
  | t + 1 => match cmds with
    | [] => p | c :: cs => match stepCoord p c with | some q => evalRouteNat q cs t | none => p

/-- Step expansion of `evalRouteNat` on a nonempty command list. -/
theorem evalRouteNat_succ_cons (p : Coord) (c : MoveCmd) (cs : List MoveCmd) (t : ℕ) :
    evalRouteNat p (c :: cs) (t + 1) =
      match stepCoord p c with | some q => evalRouteNat q cs t | none => p := by rfl

/-- Position trace over ticks `0..48`, remaining at the final cell after `cmds` ends. -/
@[expose] def routeTrace (s : Coord) (cmds : List MoveCmd) (t : Fin 49) : Coord :=
  evalRouteNat s cmds t.1

/-- Definitional expansion of `routeTrace`. -/
theorem routeTrace_def (s : Coord) (cmds : List MoveCmd) (t : Fin 49) :
    routeTrace s cmds t = evalRouteNat s cmds t.1 := by rfl

/-- Recursive legality check along command tail `cmds` from cell `p` with absorption flag
`arrived`. -/
@[expose] def legalSteps (walls : Coord → Bool) (g : Coord) (arrived : Bool) (p : Coord) :
    List MoveCmd → Bool
  | [] => true
  | c :: cs => match stepCoord p c with
    | none => false
    | some q =>
      !walls q && (!arrived || q == g) && legalSteps walls g (arrived || q == g) q cs

/-- Legal route predicate (`cmds.length ≤ 48`, wall-free, in-bounds, absorbing at goal `g`). -/
@[expose] def isLegalRoute (walls : Coord → Bool) (s g : Coord) (cmds : List MoveCmd) : Bool :=
  cmds.length ≤ 48 && !walls s && legalSteps walls g (s == g) s cmds

/-- Earliest tick `t ∈ {0..48}` at which trace `tr` occupies goal `g`, if any. -/
@[expose] def firstArrival (g : Coord) (tr : Fin 49 → Coord) : Option (Fin 49) :=
  (List.finRange 49).find? fun t ↦ tr t == g

/-- Power of `2` for bitmask row encoding on the `16 × 16` grid. -/
@[expose] def pow2Small : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256
  | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768
  | _ => 0

/-- Bitmask BFS neighbor insertion helper returning `none` once `(gx, gy)` is reached. -/
@[expose] def pushCell (gx gy x y : ℕ) (st : Option (List ℕ × List (ℕ × ℕ))) :
    Option (List ℕ × List (ℕ × ℕ)) :=
  match st with
  | none => none
  | some (vis, nxt) =>
    let r := vis.getD y 0; let bit := pow2Small x
    if (r / bit) % 2 == 1 then st
    else if x == gx && y == gy then none
    else some (vis.set y (r + bit), (x, y) :: nxt)

/-- Expand one BFS frontier layer on the `16 × 16` four-neighbor grid. -/
@[expose] def bfsExpand (gx gy : ℕ) (vis : List ℕ) (frontier : List (ℕ × ℕ)) :
    Option (List ℕ × List (ℕ × ℕ)) :=
  frontier.foldl (fun st (x, y) ↦
    let st := if 0 < y then pushCell gx gy x (y - 1) st else st
    let st := if y < 15 then pushCell gx gy x (y + 1) st else st
    let st := if 0 < x then pushCell gx gy (x - 1) y st else st
    if x < 15 then pushCell gx gy (x + 1) y st else st) (some (vis, []))

/-- Fuel-bounded BFS distance accumulator returning `256` if unreachable within `fuel`. -/
@[expose] def bfsStep (gx gy : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ
  | 0, _, _, _ => 256
  | fuel + 1, dist, vis, frontier =>
    if frontier.isEmpty then 256
    else match bfsExpand gx gy vis frontier with
      | none => dist + 1
      | some (vis', nxt) => bfsStep gx gy fuel (dist + 1) vis' nxt

/-- Initial row-bitmask table encoding `walls` and start cell `(px, py)`. -/
@[expose] def mkWallVis (walls : Coord → Bool) (px py : ℕ) : List ℕ :=
  List.ofFn fun y : Fin 16 ↦
    Fin.foldl 16 (fun m x ↦
      if walls (x, y) || (x.1 == px && y.1 == py) then m + pow2Small x.1 else m) 0

/-- Shortest four-neighbor grid distance from `p` to `g` respecting `walls` (`256` if none). -/
@[expose] def gridDist (walls : Coord → Bool) (p g : Coord) : ℕ :=
  if walls p || walls g then 256
  else if p == g then 0
  else bfsStep g.1.1 g.2.1 256 0 (mkWallVis walls p.1.1 p.2.1) [(p.1.1, p.2.1)]

/-- Delivery cost `c_i` (`eq:routing-objective`): arrival tick `τ_i`, or `100 + 48 + d_i`. -/
@[expose] def deliveryCost (walls : Coord → Bool) (s g : Coord) (cmds : List MoveCmd) : ℕ :=
  let tr := routeTrace s cmds
  match firstArrival g tr with
  | some t => t.1 | none => 100 + 48 + gridDist walls (tr ⟨48, by decide⟩) g

/-- Number of vertex conflicts (`tr₁ t = tr₂ t`) across ticks `0..48`. -/
def vertexConflicts (tr₁ tr₂ : Fin 49 → Coord) : ℕ :=
  (Finset.univ.filter fun t : Fin 49 ↦ tr₁ t = tr₂ t).card

/-- Definitional expansion of `vertexConflicts`. -/
theorem vertexConflicts_def (tr₁ tr₂ : Fin 49 → Coord) :
    vertexConflicts tr₁ tr₂ = (Finset.univ.filter fun t : Fin 49 ↦ tr₁ t = tr₂ t).card := by rfl

/-- Number of edge-swap conflicts across transitions `0..47`. -/
def swapConflicts (tr₁ tr₂ : Fin 49 → Coord) : ℕ :=
  (Finset.univ.filter fun t : Fin 48 ↦
    tr₁ t.castSucc = tr₂ t.succ ∧ tr₂ t.castSucc = tr₁ t.succ ∧
      tr₁ t.castSucc ≠ tr₂ t.castSucc).card

/-- Definitional expansion of `swapConflicts`. -/
theorem swapConflicts_def (tr₁ tr₂ : Fin 49 → Coord) :
    swapConflicts tr₁ tr₂ = (Finset.univ.filter fun t : Fin 48 ↦
      tr₁ t.castSucc = tr₂ t.succ ∧ tr₂ t.castSucc = tr₁ t.succ ∧
        tr₁ t.castSucc ≠ tr₂ t.castSucc).card := by rfl

/-- Total pairwise conflicts `C_{ij}` (`eq:routing-objective`,
`appendices/routing-task.tex:41`). -/
def pairConflicts (tr₁ tr₂ : Fin 49 → Coord) : ℕ :=
  vertexConflicts tr₁ tr₂ + swapConflicts tr₁ tr₂

/-- Definitional expansion of `pairConflicts`. -/
theorem pairConflicts_def (tr₁ tr₂ : Fin 49 → Coord) :
    pairConflicts tr₁ tr₂ = vertexConflicts tr₁ tr₂ + swapConflicts tr₁ tr₂ := by rfl

/-- Pairwise conflict count is symmetric in the two robot traces. -/
theorem pairConflicts_comm (tr₁ tr₂ : Fin 49 → Coord) :
    pairConflicts tr₁ tr₂ = pairConflicts tr₂ tr₁ := by
  simp only [pairConflicts_def, vertexConflicts_def, swapConflicts_def]; congr 1
  · congr 1; ext t; simp [eq_comm]
  · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩

/-- Distinct start cells (`tr₁ 0 ≠ tr₂ 0`) bound total pairwise conflict events by `48`
(`appendices/routing-results.tex`, line 183). -/
theorem pairConflicts_le_48 {tr₁ tr₂ : Fin 49 → Coord} (hstart : tr₁ 0 ≠ tr₂ 0) :
    pairConflicts tr₁ tr₂ ≤ 48 := by
  let sV := Finset.univ.filter fun t : Fin 48 ↦ tr₁ t.succ = tr₂ t.succ
  let sS := Finset.univ.filter fun t : Fin 48 ↦
    tr₁ t.castSucc = tr₂ t.succ ∧ tr₂ t.castSucc = tr₁ t.succ ∧ tr₁ t.castSucc ≠ tr₂ t.castSucc
  have hpos : ∀ {t : Fin 49}, tr₁ t = tr₂ t → 0 < t.1 := fun {t} ht ↦
    Nat.pos_of_ne_zero fun h ↦ hstart ((Fin.ext h : t = 0) ▸ ht)
  have hV_le : vertexConflicts tr₁ tr₂ ≤ sV.card := by
    rw [vertexConflicts_def]
    refine Finset.card_le_card_of_injOn (fun t : Fin 49 ↦ ⟨t.1 - 1, by omega⟩) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢; have ht0 := hpos ht.2
      have hsucc : (⟨t.1 - 1, by omega⟩ : Fin 48).succ = t := by ext; simp [Fin.succ]; omega
      exact ⟨Finset.mem_univ _, by simpa [hsucc] using ht.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have hv1 := hpos ht₁.2; have hv2 := hpos ht₂.2
      have hval := congrArg Fin.val heq; ext; dsimp only at hval; omega
  have hdisj : Disjoint sV sS := Finset.disjoint_left.mpr fun t htV htS ↦ by
    rw [Finset.mem_filter] at htV htS
    exact htS.2.2.2 (htS.2.1.trans (htV.2.symm.trans htS.2.2.1.symm))
  have hunion := (Finset.card_le_univ (sV ∪ sS)).trans_eq (Fintype.card_fin 48)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  rw [pairConflicts_def]; change vertexConflicts tr₁ tr₂ + sS.card ≤ 48; omega

/-- Absolute difference `|a - b|` on `ℕ`. -/
@[expose] def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

/-- Definitional expansion of `absDiff`. -/
theorem absDiff_def (a b : ℕ) : absDiff a b = if a ≤ b then b - a else a - b := by rfl

private lemma absDiff_step {a b k : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    absDiff a k ≤ absDiff b k + 1 := by simp only [absDiff]; split_ifs <;> omega

/-- Manhattan distance `|x - gx| + |y - gy|` on the `16 × 16` grid. -/
@[expose] def manhDist (g p : Coord) : ℕ := absDiff p.1.1 g.1.1 + absDiff p.2.1 g.2.1

/-- Definitional expansion of `manhDist`. -/
theorem manhDist_def (g p : Coord) : manhDist g p = absDiff p.1.1 g.1.1 + absDiff p.2.1 g.2.1 := by
  rfl

/-- Manhattan distance from a cell to itself is zero. -/
theorem manhDist_self (g : Coord) : manhDist g g = 0 := by simp [manhDist, absDiff]

/-- Every single grid command changes Manhattan distance to `g` by at most `1`. -/
theorem manhDist_step_lipschitz (g p : Coord) (c : MoveCmd) :
    match stepCoord p c with | some q => manhDist g p ≤ manhDist g q + 1 | none => True := by
  have hstep : ∀ {x₁ y₁ x₂ y₂ : ℕ},
      (x₁ = x₂ ∧ (y₁ + 1 = y₂ ∨ y₂ + 1 = y₁)) ∨ (y₁ = y₂ ∧ (x₁ + 1 = x₂ ∨ x₂ + 1 = x₁)) →
      absDiff x₁ g.1.1 + absDiff y₁ g.2.1 ≤ absDiff x₂ g.1.1 + absDiff y₂ g.2.1 + 1 := by
    rintro x₁ y₁ x₂ y₂ (⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      [have := absDiff_step (k := g.2.1) h; have := absDiff_step (k := g.1.1) h] <;> omega
  cases c <;> simp only [stepCoord]
  · split_ifs with h <;> [exact hstep (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩); trivial]
  · split_ifs with h <;> [exact hstep (Or.inl ⟨rfl, Or.inl rfl⟩); trivial]
  · split_ifs with h <;> [exact hstep (Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩); trivial]
  · split_ifs with h <;> [exact hstep (Or.inr ⟨rfl, Or.inl rfl⟩); trivial]
  · simp

private lemma evalRouteNat_potential_le {walls : Coord → Bool} {g : Coord} (φ : Coord → ℕ)
    (hlip : ∀ p : Coord, ∀ c : MoveCmd, walls p = false →
      match stepCoord p c with | some q => walls q = false → φ p ≤ φ q + 1 | none => True) :
    ∀ (cmds : List MoveCmd) (p : Coord) (arrived : Bool) (t : ℕ),
      walls p = false → legalSteps walls g arrived p cmds = true →
      φ p ≤ φ (evalRouteNat p cmds t) + t := by
  intro cmds; induction cmds with
  | nil => intro p _ t _ _; cases t <;> simp [evalRouteNat]
  | cons c cs ih =>
    intro p arrived t hp hleg; cases t with
    | zero => simp [evalRouteNat]
    | succ t' =>
      simp only [legalSteps] at hleg
      cases hstep : stepCoord p c with
      | none => simp [hstep] at hleg
      | some q =>
        rw [hstep] at hleg; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hleg
        have hstep_lip := hlip p c hp; rw [hstep] at hstep_lip
        have h1 := hstep_lip hleg.1.1; have h2 := ih q (arrived || q == g) t' hleg.1.1 hleg.2
        simp only [evalRouteNat, hstep]; omega

/-- Any wall-respecting `1`-Lipschitz potential `φ` with `φ g = 0` and `φ s ≤ 148` lower-bounds
the delivery cost of every legal route from `s` to `g`. -/
theorem deliveryCost_ge_of_potential {walls : Coord → Bool} {s g : Coord}
    {cmds : List MoveCmd} (φ : Coord → ℕ) (hg : φ g = 0) (hs_le : φ s ≤ 148)
    (hlip : ∀ p : Coord, ∀ c : MoveCmd, walls p = false →
      match stepCoord p c with | some q => walls q = false → φ p ≤ φ q + 1 | none => True)
    (hleg : isLegalRoute walls s g cmds = true) : φ s ≤ deliveryCost walls s g cmds := by
  simp only [isLegalRoute, Bool.and_eq_true, Bool.not_eq_true'] at hleg; dsimp only [deliveryCost]
  cases harr : firstArrival g (routeTrace s cmds) with
  | none => dsimp only; omega
  | some t =>
    dsimp only; rw [firstArrival] at harr
    have hmem : routeTrace s cmds t = g :=
      beq_iff_eq.mp (@List.find?_some _ (fun u ↦ routeTrace s cmds u == g) _ _ harr)
    have hpot := evalRouteNat_potential_le φ hlip cmds s (s == g) t.1 hleg.1.2 hleg.2
    rw [show evalRouteNat s cmds t.1 = routeTrace s cmds t from rfl, hmem, hg, zero_add] at hpot
    exact hpot

/-- An undelivered robot incurs delivery cost at least `148`. -/
theorem deliveryCost_ge_148_of_not_arrived (walls : Coord → Bool) {s g : Coord}
    {cmds : List MoveCmd} (hnone : firstArrival g (routeTrace s cmds) = none) :
    148 ≤ deliveryCost walls s g cmds := by simp only [deliveryCost, hnone]; omega

/-- Reaching `g` at tick `d < 49` alongside a lower bound `d ≤ deliveryCost` certifies arrival
and exact cost `deliveryCost = d`. -/
theorem arrived_at_le {walls : Coord → Bool} {s g : Coord} {cmds : List MoveCmd}
    {d : ℕ} (hd : d < 49) (hlb : d ≤ deliveryCost walls s g cmds)
    (hreach : evalRouteNat s cmds d = g) :
    (firstArrival g (routeTrace s cmds)).isSome = true ∧ deliveryCost walls s g cmds = d := by
  have htr : routeTrace s cmds ⟨d, hd⟩ = g := hreach
  cases hfa : firstArrival g (routeTrace s cmds) with
  | none =>
    have := List.find?_eq_none.mp hfa ⟨d, hd⟩ (List.mem_finRange _)
    simp [htr] at this
  | some t =>
    obtain ⟨_, i, hi, hget, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hfa
    have ht_eq : t.1 = i := by rw [← hget, List.getElem_finRange]; rfl
    have hle : i ≤ d := by
      by_contra hgt
      have hfalse := hfirst d (Nat.lt_of_not_ge hgt)
      have hidx : (List.finRange 49)[d]'(by simpa using Nat.lt_trans (Nat.lt_of_not_ge hgt) hi) =
          ⟨d, hd⟩ := Fin.ext (by simp)
      rw [hidx, htr, beq_self_eq_true] at hfalse; exact Bool.false_ne_true hfalse
    have hdc : deliveryCost walls s g cmds = t.1 := by dsimp only [deliveryCost]; rw [hfa]
    exact ⟨rfl, by omega⟩

private lemma routeTrace_nil (s : Coord) (t : Fin 49) : routeTrace s [] t = s := by
  rcases t with ⟨_ | k, _⟩ <;> rfl

/-- Two stationary routes starting at distinct cells incur zero pairwise conflicts. -/
theorem pairConflicts_nil_nil {s₁ s₂ : Coord} (hne : s₁ ≠ s₂) :
    pairConflicts (routeTrace s₁ []) (routeTrace s₂ []) = 0 := by
  rw [pairConflicts_def, vertexConflicts_def, swapConflicts_def, Nat.add_eq_zero_iff]
  exact ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h ↦
      hne (by simpa [routeTrace_nil] using h)),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ h ↦
      hne (by simpa [routeTrace_nil] using h.1))⟩

/-- Stationary delivery cost from `s ≠ g` equals `148 + gridDist walls s g`. -/
theorem deliveryCost_nil_of_ne (walls : Coord → Bool) {s g : Coord} (hne : s ≠ g) :
    deliveryCost walls s g [] = 148 + gridDist walls s g := by
  have hfa : firstArrival g (routeTrace s []) = none :=
    List.find?_eq_none.mpr fun t _ ↦ by simp [routeTrace_nil, hne]
  simp [deliveryCost, hfa, routeTrace_nil]

/-- Inline 2-robot collision example (`sec:main-routing`, lines 327–345,
`figures/routing-inline-collision.pdf`): colliding gives `104`, waiting 1 tick gives `5`. -/
theorem inline_collision_example :
    let walls : Coord → Bool := fun _ ↦ false
    let sA : Coord := (0, 1); let gA : Coord := (2, 1)
    let sB : Coord := (1, 2); let gB : Coord := (1, 0)
    let cmdA : List MoveCmd := [.right, .right]
    let cmdB_clash : List MoveCmd := [.up, .up]
    let cmdB_wait : List MoveCmd := [.wait, .up, .up]
    deliveryCost walls sA gA cmdA + deliveryCost walls sB gB cmdB_clash +
        100 * pairConflicts (routeTrace sA cmdA) (routeTrace sB cmdB_clash) = 104 ∧
      deliveryCost walls sA gA cmdA + deliveryCost walls sB gB cmdB_wait +
        100 * pairConflicts (routeTrace sA cmdA) (routeTrace sB cmdB_wait) = 5 := by
  decide

end RoutingKinematics

/-! ### 2. Global Loss, Local Objectives, Audit Error Identity, and Factor Structure -/

section RoutingAuditModel

/-- Flatten a 3-block plan indexed by `owner : Fin 9 → Fin 3` into a 9-robot command array. -/
def flattenPlan {α : Type*} (owner : Fin 9 → Fin 3)
    (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → α) (i : Fin 9) : α := x (owner i) ⟨i, rfl⟩

/-- Definitional expansion of `flattenPlan`. -/
theorem flattenPlan_def {α : Type*} (owner : Fin 9 → Fin 3)
    (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → α) (i : Fin 9) :
    flattenPlan owner x i = x (owner i) ⟨i, rfl⟩ := by rfl

private lemma flattenPlan_blockUpdate_of_eq {α : Type*} (owner : Fin 9 → Fin 3)
    (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → α) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → α) {i : Fin 9} (hi : owner i = b) :
    flattenPlan owner (blockUpdate x b u) i = u ⟨i, hi⟩ := by subst hi; simp [flattenPlan_def]

private lemma flattenPlan_of_eq {α : Type*} (owner : Fin 9 → Fin 3)
    (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → α) {b : Fin 3} {i : Fin 9} (hi : owner i = b) :
    flattenPlan owner x i = x b ⟨i, hi⟩ := by subst hi; rfl

@[simp] private lemma flattenPlan_blockUpdate_of_ne {α : Type*} (owner : Fin 9 → Fin 3)
    (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → α) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → α) {i : Fin 9} (hi : owner i ≠ b) :
    flattenPlan owner (blockUpdate x b u) i = flattenPlan owner x i := by
  simp [flattenPlan_def, blockUpdate_of_ne x hi]

/-- Nine-robot global routing loss (`eq:routing-objective`). -/
def routingLoss (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (p : Fin 9 → List MoveCmd) : ℝ :=
  (∑ i : Fin 9, (deliveryCost walls (starts i) (goals i) (p i) : ℝ)) +
    100 * ∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
      (pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (p j)) : ℝ)

/-- Definitional expansion of `routingLoss`. -/
theorem routingLoss_def (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (p : Fin 9 → List MoveCmd) :
    routingLoss walls starts goals p =
      (∑ i : Fin 9, (deliveryCost walls (starts i) (goals i) (p i) : ℝ)) +
        100 * ∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
          (pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (p j)) : ℝ) := by
  rfl

/-- Agent `b`'s local routing objective (`eq:routing-local-main`). -/
def routingLocal (walls : Coord → Bool) (starts goals : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (b : Fin 3) (u : {i : Fin 9 // owner i = b} → List MoveCmd) : ℝ :=
  (∑ i : {i : Fin 9 // owner i = b}, (deliveryCost walls (starts i.1) (goals i.1) (u i) : ℝ)) +
    100 * ∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1),
        (pairConflicts (routeTrace (starts i.1) (u i))
          (routeTrace (starts j.1) (u j)) : ℝ)

/-- Definitional expansion of `routingLocal`. -/
theorem routingLocal_def (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (b : Fin 3) (u : {i : Fin 9 // owner i = b} → List MoveCmd) :
    routingLocal walls starts goals owner b u =
      (∑ i : {i : Fin 9 // owner i = b}, (deliveryCost walls (starts i.1) (goals i.1) (u i) : ℝ)) +
        100 * ∑ i : {i : Fin 9 // owner i = b},
          ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1),
            (pairConflicts (routeTrace (starts i.1) (u i))
              (routeTrace (starts j.1) (u j)) : ℝ) := by rfl

/-- Implemented routing correction (`eq:routing-correction-main`) covering external pairs in
`knownPairs` with frozen peer routes `x`. -/
def routingImplCorrection (starts : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) : ℝ :=
  100 * ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ knownPairs),
      ((pairConflicts (routeTrace (starts i.1) (u i))
          (routeTrace (starts j) (flattenPlan owner x j)) : ℝ) -
        (pairConflicts (routeTrace (starts i.1) (x b i))
          (routeTrace (starts j) (flattenPlan owner x j)) : ℝ))

/-- Definitional expansion of `routingImplCorrection`. -/
theorem routingImplCorrection_def (starts : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    routingImplCorrection starts owner knownPairs b u x =
      100 * ∑ i : {i : Fin 9 // owner i = b},
        ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ knownPairs),
          ((pairConflicts (routeTrace (starts i.1) (u i))
              (routeTrace (starts j) (flattenPlan owner x j)) : ℝ) -
            (pairConflicts (routeTrace (starts i.1) (x b i))
              (routeTrace (starts j) (flattenPlan owner x j)) : ℝ)) := by rfl

/-- Total conflicts of block `b`'s candidate `u` with undiscovered external pairs against `x`
(`eq:routing-audit-error`). -/
def missingConflicts (starts : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) : ℕ :=
  ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∉ knownPairs),
      pairConflicts (routeTrace (starts i.1) (u i))
        (routeTrace (starts j) (flattenPlan owner x j))

/-- Definitional expansion of `missingConflicts`. -/
theorem missingConflicts_def (starts : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    missingConflicts starts owner knownPairs b u x =
      ∑ i : {i : Fin 9 // owner i = b},
        ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∉ knownPairs),
          pairConflicts (routeTrace (starts i.1) (u i))
            (routeTrace (starts j) (flattenPlan owner x j)) := by rfl

private def sumUpper (f : Fin 9 → Fin 9 → ℝ) : ℝ :=
  ∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j), f i j

private def traceConf (starts : Fin 9 → Coord) (p q : Fin 9 → List MoveCmd) (i j : Fin 9) : ℝ :=
  (pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (q j)) : ℝ)

private lemma sum_subtype_owner_eq {α : Type*} [AddCommMonoid α] (owner : Fin 9 → Fin 3)
    (b : Fin 3) (f : Fin 9 → α) :
    (∑ i : {i : Fin 9 // owner i = b}, f i.1) = ∑ i : Fin 9, if owner i = b then f i else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_subtype_owner_pair_eq (owner : Fin 9 → Fin 3) (b : Fin 3)
    (f : Fin 9 → Fin 9 → ℝ) :
    (∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1), f i.1 j.1) =
      sumUpper fun i j ↦ if owner i = b ∧ owner j = b then f i j else 0 := by
  have hinner : ∀ i : {i : Fin 9 // owner i = b},
      (∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1), f i.1 j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i.1 < j),
          if owner j = b then f i.1 j else 0 := fun i ↦ by
    rw [Finset.sum_filter,
      sum_subtype_owner_eq owner b (fun j ↦ if i.1 < j then f i.1 j else 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hinner i), sum_subtype_owner_eq owner b (fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j), if owner j = b then f i j else 0),
    sumUpper]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : owner i = b <;> simp [hi]

private lemma sum_subtype_owner_ext_eq (owner : Fin 9 → Fin 3) (b : Fin 3)
    (f : Fin 9 → Fin 9 → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    (∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b), f i.1 j) =
      sumUpper fun i j ↦
        if (owner i = b ∧ owner j ≠ b) ∨ (owner i ≠ b ∧ owner j = b) then f i j else 0 := by
  rw [sum_subtype_owner_eq owner b (fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b), f i j), sumUpper]
  simp only [Finset.sum_filter]
  have hsp : ∀ i j : Fin 9, (if owner i = b then if owner j ≠ b then f i j else 0 else 0) =
      (if i < j then if owner i = b ∧ owner j ≠ b then f i j else 0 else 0) +
      (if j < i then if owner i = b ∧ owner j ≠ b then f i j else 0 else 0) := fun i j ↦ by
    by_cases hi : owner i = b <;> by_cases hj : owner j = b
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rcases lt_or_gt_of_ne hij with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    · simp [hi, hj]
    · simp [hi, hj]
  have hswap : (∑ i : Fin 9, ∑ j : Fin 9,
      if j < i then if owner i = b ∧ owner j ≠ b then f i j else 0 else 0) =
      ∑ i : Fin 9, ∑ j : Fin 9,
        if i < j then if owner i ≠ b ∧ owner j = b then f i j else 0 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]; split_ifs <;> tauto
  calc (∑ i : Fin 9, if owner i = b then ∑ j : Fin 9, if owner j ≠ b then f i j else 0 else 0)
      = ∑ i : Fin 9, ∑ j : Fin 9,
          (if owner i = b then if owner j ≠ b then f i j else 0 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by by_cases hi : owner i = b <;> simp [hi]
    _ = _ := by
        simp_rw [hsp, Finset.sum_add_distrib]; rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases h1 : owner i = b <;> by_cases h2 : owner j = b <;> simp [h1, h2]

private lemma sum_ext_pairs_eq (owner : Fin 9 → Fin 3) (f : Fin 9 → Fin 9 → ℝ) :
    (∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2}, f q.1.1 q.1.2) =
      sumUpper fun i j ↦ if owner i ≠ owner j then f i j else 0 := by
  have hbij : (∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2}, f q.1.1 q.1.2) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 9 × Fin 9 ↦ q.1 < q.2 ∧ owner q.1 ≠ owner q.2),
        f q.1 q.2 :=
    Finset.sum_bij (fun q _ ↦ q.1) (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type, sumUpper]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h1 : i < j <;> by_cases h2 : owner i ≠ owner j <;> simp [h1, h2]

private lemma routingLoss_flattenPlan_eq (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (x : ∀ b : Fin 3, {i : Fin 9 // owner i = b} → List MoveCmd) :
    routingLoss walls starts goals (flattenPlan owner x) =
      (∑ b : Fin 3, routingLocal walls starts goals owner b (x b)) +
        100 * ∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2},
          traceConf starts (flattenPlan owner x) (flattenPlan owner x) q.1.1 q.1.2 := by
  let xp := flattenPlan owner x
  let deliv : Fin 9 → ℝ := fun i ↦ (deliveryCost walls (starts i) (goals i) (xp i) : ℝ)
  let pc := traceConf starts xp xp
  have hdeliv : (∑ b : Fin 3, ∑ i : {i : Fin 9 // owner i = b},
      (deliveryCost walls (starts i.1) (goals i.1) (x b i) : ℝ)) = ∑ i : Fin 9, deliv i := by
    have hrew : ∀ b, (∑ i : {i : Fin 9 // owner i = b},
        (deliveryCost walls (starts i.1) (goals i.1) (x b i) : ℝ)) =
        ∑ i : Fin 9, if owner i = b then deliv i else 0 := fun b ↦ by
      rw [← sum_subtype_owner_eq owner b deliv]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [deliv, xp]; rw [flattenPlan_of_eq _ _ i.2]
    simp_rw [hrew]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_eq_single (owner i) (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
  have hp_int : ∀ b : Fin 3,
      (∑ i : {i : Fin 9 // owner i = b},
        ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1),
          (pairConflicts (routeTrace (starts i.1) (x b i))
            (routeTrace (starts j.1) (x b j)) : ℝ)) =
        sumUpper fun i j ↦ if owner i = b ∧ owner j = b then pc i j else 0 := fun b ↦ by
    rw [← sum_subtype_owner_pair_eq owner b pc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pc, traceConf, xp, flattenPlan_of_eq _ _ i.2, flattenPlan_of_eq _ _ j.2]
  have hp_sum_int :
      (∑ b : Fin 3, sumUpper fun i j ↦ if owner i = b ∧ owner j = b then pc i j else 0) =
        sumUpper fun i j ↦ if owner i = owner j then pc i j else 0 := by
    simp only [sumUpper]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : owner i = owner j
    · rw [Finset.sum_eq_single (owner i) (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hij]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hij
  have hcomb : (sumUpper fun i j ↦ if owner i = owner j then pc i j else 0) +
      (sumUpper fun i j ↦ if owner i ≠ owner j then pc i j else 0) = sumUpper pc := by
    simp only [sumUpper, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : owner i = owner j <;> simp [h]
  rw [routingLoss_def]; change (∑ i : Fin 9, deliv i) + 100 * sumUpper pc = _
  simp_rw [routingLocal_def, Finset.sum_add_distrib, hp_int, hdeliv, ← Finset.mul_sum, hp_sum_int]
  rw [sum_ext_pairs_eq owner pc]; linarith

private lemma condChange_routingLoss_eq (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (b : Fin 3) (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    condChange (fun z ↦ routingLoss walls starts goals (flattenPlan owner z)) x b u =
      (routingLocal walls starts goals owner b u -
        routingLocal walls starts goals owner b (x b)) +
        100 * ∑ i : {i : Fin 9 // owner i = b},
          ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b),
            (traceConf starts (flattenPlan owner (blockUpdate x b u)) (flattenPlan owner x)
              i.1 j - traceConf starts (flattenPlan owner x) (flattenPlan owner x) i.1 j) := by
  rw [condChange_def, routingLoss_flattenPlan_eq, routingLoss_flattenPlan_eq]
  let xp := flattenPlan owner x; let up := flattenPlan owner (blockUpdate x b u)
  let cdiff : Fin 9 → Fin 9 → ℝ := fun i j ↦ traceConf starts up up i j - traceConf starts xp xp i j
  let extSum (p : Fin 9 → List MoveCmd) :=
    ∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2}, traceConf starts p p q.1.1 q.1.2
  let extB := ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b),
      (traceConf starts up xp i.1 j - traceConf starts xp xp i.1 j)
  have hloc : (∑ b' : Fin 3, routingLocal walls starts goals owner b' (blockUpdate x b u b')) -
      (∑ b' : Fin 3, routingLocal walls starts goals owner b' (x b')) =
      routingLocal walls starts goals owner b u -
        routingLocal walls starts goals owner b (x b) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_eq_single b (fun b' _ hb' ↦ by rw [blockUpdate_of_ne x hb', sub_self])
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by rw [blockUpdate_self])
  have hext : extSum up - extSum xp = extB := by
    have hrhs : (∑ i : {i : Fin 9 // owner i = b},
        ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b), cdiff i.1 j) = extB :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        simp only [cdiff, traceConf, up, xp,
          flattenPlan_blockUpdate_of_ne _ _ _ _ (Finset.mem_filter.mp hj).2]
    rw [← hrhs]; dsimp only [extSum]; rw [← Finset.sum_sub_distrib]
    change (∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2}, cdiff q.1.1 q.1.2) = _
    rw [sum_ext_pairs_eq owner cdiff, sum_subtype_owner_ext_eq owner b cdiff
      (fun i j ↦ by simp only [cdiff, traceConf, pairConflicts_comm]), sumUpper, sumUpper]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : owner i = b <;> by_cases hj : owner j = b
    · simp [hi, hj]
    · simp [hi, hj, Ne.symm]
    · simp [hi, hj]
    · simp [cdiff, traceConf, up, xp, hi, hj, flattenPlan_blockUpdate_of_ne _ _ _ _ hi,
        flattenPlan_blockUpdate_of_ne _ _ _ _ hj]
  change _ + 100 * extSum up - (_ + 100 * extSum xp) = _ + 100 * extB; linarith

/-- Exact routing audit score error identity (`eq:routing-audit-error`):
`R̂_b(u; x) - R_b(u; x) = -100 * (C_{b,miss}(u) - C_{b,miss}(x_b))`. -/
theorem routing_audit_error_eq (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    routingImplCorrection starts owner knownPairs b u x -
        exactCorrection (fun z ↦ routingLoss walls starts goals (flattenPlan owner z))
          (routingLocal walls starts goals owner) b u x =
      -100 * ((missingConflicts starts owner knownPairs b u x : ℝ) -
        (missingConflicts starts owner knownPairs b (x b) x : ℝ)) := by
  let d : {i : Fin 9 // owner i = b} → Fin 9 → ℝ := fun i j ↦
    traceConf starts (flattenPlan owner (blockUpdate x b u)) (flattenPlan owner x) i.1 j -
      traceConf starts (flattenPlan owner x) (flattenPlan owner x) i.1 j
  let extK := ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ knownPairs), d i j
  let extM := ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∉ knownPairs), d i j
  have himpl : routingImplCorrection starts owner knownPairs b u x = 100 * extK := by
    rw [routingImplCorrection_def]
    refine congrArg (100 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [d, traceConf, flattenPlan_blockUpdate_of_eq _ _ _ _ i.2, flattenPlan_of_eq _ _ i.2]
  have hmiss : (missingConflicts starts owner knownPairs b u x : ℝ) -
      (missingConflicts starts owner knownPairs b (x b) x : ℝ) = extM := by
    simp only [missingConflicts_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [d, traceConf, flattenPlan_blockUpdate_of_eq _ _ _ _ i.2, flattenPlan_of_eq _ _ i.2]
  have hsplit : (∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b), d i j) = extK + extM := by
    dsimp only [extK, extM]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b)) (fun j : Fin 9 ↦ s(i.1, j) ∈ knownPairs)
      (d i)).symm
    rwa [Finset.filter_filter, Finset.filter_filter] at hf
  rw [exactCorrection_def, condChange_routingLoss_eq, himpl, hmiss]
  change 100 * extK - (_ - _ + 100 * (∑ i, ∑ j ∈ Finset.univ.filter _, d i j) - _) = _
  linarith

/-- Uniform deterministic correction-error bound `δ_b = 86400` for any 3-robot block partition
and distinct robot starts (`appendices/routing-results.tex`, line 183). -/
theorem routing_uniform_error_bound_86400 (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (knownPairs : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (hstarts : ∀ i j : Fin 9, i ≠ j → starts i ≠ starts j)
    (hcard : (Finset.univ.filter (fun i : Fin 9 ↦ owner i = b)).card = 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    |routingImplCorrection starts owner knownPairs b u x -
        exactCorrection (fun z ↦ routingLoss walls starts goals (flattenPlan owner z))
          (routingLocal walls starts goals owner) b u x| ≤ 86400 := by
  rw [routing_audit_error_eq]
  have hc6 : (Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b)).card = 6 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 9)))
      (p := fun j ↦ owner j = b)
    simp only [ne_eq, Finset.card_univ, Fintype.card_fin] at htot ⊢; omega
  have hmiss_le : ∀ v : {i : Fin 9 // owner i = b} → List MoveCmd,
      missingConflicts starts owner knownPairs b v x ≤ 864 := fun v ↦ by
    have hsum_le : ∀ i : {i : Fin 9 // owner i = b},
        ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∉ knownPairs),
          pairConflicts (routeTrace (starts i.1) (v i))
            (routeTrace (starts j) (flattenPlan owner x j)) ≤ 6 * 48 := fun i ↦ by
      refine (Finset.sum_le_sum fun j hj ↦ pairConflicts_le_48 (by
        have hne : i.1 ≠ j := fun heq ↦ (Finset.mem_filter.mp hj).2.1 (heq ▸ i.2)
        change routeTrace (starts i.1) (v i) 0 ≠ routeTrace (starts j) (flattenPlan owner x j) 0
        simpa [routeTrace, evalRouteNat] using hstarts i.1 j hne)).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right 48 ((Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩).trans_eq hc6)
    have hcard_sub : Fintype.card {i : Fin 9 // owner i = b} = 3 := by rwa [Fintype.card_subtype]
    exact (Finset.sum_le_sum fun i _ ↦ hsum_le i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, hcard_sub, smul_eq_mul])
  have h1 : (missingConflicts starts owner knownPairs b u x : ℝ) ≤ 864 :=
    Nat.cast_le.mpr (hmiss_le u)
  have h2 : (missingConflicts starts owner knownPairs b (x b) x : ℝ) ≤ 864 :=
    Nat.cast_le.mpr (hmiss_le (x b))
  have h1n : (0 : ℝ) ≤ missingConflicts starts owner knownPairs b u x := Nat.cast_nonneg _
  have h2n : (0 : ℝ) ≤ missingConflicts starts owner knownPairs b (x b) x := Nat.cast_nonneg _
  have habs : |(missingConflicts starts owner knownPairs b u x : ℝ) -
      (missingConflicts starts owner knownPairs b (x b) x : ℝ)| ≤ 864 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_neg, show |(100 : ℝ)| = 100 by norm_num]; linarith

/-- Pairwise factor decomposition of `routingLoss` on the 3-block partition `owner`
(`appendices/routing-results.tex`, line 193). -/
theorem isFactorDecomp_routingLoss (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) :
    let A := Sum (Fin 3) {q : Fin 9 × Fin 9 // q.1 < q.2 ∧ owner q.1 ≠ owner q.2}
    let N : A → Set (Fin 3) := fun a ↦ match a with
      | .inl b => {b} | .inr q => {owner q.1.1, owner q.1.2}
    let ℓ : A → (∀ b : Fin 3, {i : Fin 9 // owner i = b} → List MoveCmd) → ℝ := fun a x ↦
      match a with
      | .inl b => routingLocal walls starts goals owner b (x b)
      | .inr q => 100 * (pairConflicts (routeTrace (starts q.1.1) (flattenPlan owner x q.1.1))
          (routeTrace (starts q.1.2) (flattenPlan owner x q.1.2)) : ℝ)
    IsFactorDecomp (fun x ↦ routingLoss walls starts goals (flattenPlan owner x)) N ℓ ∧
      (∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃) ∧
      (depGraph N).Colorable 3 := by
  intro A N ℓ; refine ⟨(isFactorDecomp_iff _ N ℓ).mpr ⟨fun x ↦ ?_, fun a x y hxy ↦ ?_⟩, ?_, ?_⟩
  · rw [routingLoss_flattenPlan_eq, Fintype.sum_sum_type, Finset.mul_sum]; rfl
  · cases a with
    | inl b => simp [ℓ, routingLocal_def, hxy b rfl]
    | inr q => simp only [ℓ, flattenPlan_def]; rw [hxy (owner q.1.1) (by simp [N]),
        hxy (owner q.1.2) (by simp [N])]
  · intro a b₁ b₂ b₃ h1 h2 h3; cases a with
    | inl b => simp only [N, Set.mem_singleton_iff] at h1 h2 h3; exact Or.inl (h1.trans h2.symm)
    | inr q =>
      simp only [N, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> tauto
  · exact ⟨SimpleGraph.Coloring.mk id fun hadj ↦ hadj.ne⟩

end RoutingAuditModel

end Papers.arxiv_2610_28286

end
