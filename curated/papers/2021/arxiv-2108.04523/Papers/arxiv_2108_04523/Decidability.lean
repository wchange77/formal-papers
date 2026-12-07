module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stavros Tripakis, Karen Rudie,
   "Decentralized Observation of Discrete-Event Systems: At Least One Can Tell",
   arXiv:2108.04523, https://arxiv.org/abs/2108.04523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2108_04523.Automata
public import Papers.arxiv_2108_04523.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_04523.Equivalences

/-!
# Decidability and `O(p^(n+2) · m^(n+1))` Complexity of OCT

Formalizes Section 4.1 (Theorem 6, `thm_OCT-poly-time`, `main.tex:549-581`) of Stavros Tripakis
and Karen Rudie, *Decentralized Observation of Discrete-Event Systems: At Least One Can Tell*
(`arXiv:2108.04523`), together with concrete non-degenerate positive witnesses.

## Main definitions

- `reachAcceptM`: executable worklist DFS graph-reachability algorithm over `Fin N` instrumented
  in `Cslib.Algorithms.Lean.TimeM ℕ Bool`, charging every visited-table initialization cell,
  every vertex pop/accept check, and every outgoing edge inspection.
- `prodStateEquiv`: computable mixed-radix bijection `ProdState (Fin a) (Fin b) (Fin c) n ≃
  Fin (a ^ n * b * c)`.
- `decideOCTM`, `decideOCTEquivM`: computable timed decision procedures for `OCT` on finite DFAs.
- `decidableOCT`: computable `Decidable` instance for `OCT` on indexed DFAs.
- `octTimeConst`: explicit complexity constant depending only on the number of agents `n` and
  alphabet cardinality `k`.

## Main results

- `reachAcceptM_correct`, `reachAcceptM_time_le`: soundness, completeness, and linear
  `O((1 + edgeCost · maxDeg) · N)` time bound for worklist graph reachability.
- `decideOCTM_correct`, `decideOCTM_time_le`: correctness and explicit
  `octTimeConst n k · p^(n + 2) · m^(n + 1)` time bound for deciding `OCT` on DFAs with `m`
  and `p` states.
- `thm_oct_decidable_poly_time`: Theorem 6 (`thm_OCT-poly-time`, `main.tex:549-554`), showing
  that for fixed alphabet `α` and `n` agents, `OCT` for DFAs of state cardinalities `m` and `p`
  is decidable in time `O(p^(n + 2) · m^(n + 1))`.
- `pos_oct_nonvacuity_witness`: non-degenerate 2-agent infinite regular language witness where
  neither agent alone can decide every string, `OCT` holds, and finite-state observers exist.
-/

public section

namespace Papers.arxiv_2108_04523

open Cslib.Algorithms.Lean

/-! ### Verified Linear-Time Worklist Graph Reachability in `TimeM` -/

/-- Scans a list of outgoing neighbors `nbrs` of a vertex, charging `edgeCost` ticks per edge
inspection and pushing each newly discovered vertex onto `stack`. -/
def scanNeighborsM {N : ℕ} (edgeCost : ℕ) :
    List (Fin N) → Vector Bool N → List (Fin N) → TimeM ℕ (Vector Bool N × List (Fin N))
  | [], vis, stack => pure (vis, stack)
  | v :: rest, vis, stack => do
    TimeM.tick edgeCost
    if vis[v.1] then
      scanNeighborsM edgeCost rest vis stack
    else
      scanNeighborsM edgeCost rest (vis.set v.1 true) (v :: stack)

/-- Fuel-bounded DFS worklist loop searching for an accepting vertex in `Fin N`, charging `2`
ticks per popped vertex (pop + accept check) plus the neighbor-scan cost. -/
def dfsLoopM {N : ℕ} (edgeCost : ℕ) (adj : Fin N → List (Fin N)) (isAccept : Fin N → Bool) :
    ℕ → Vector Bool N → List (Fin N) → TimeM ℕ Bool
  | _, _, [] => pure false
  | 0, _, _ => pure false
  | fuel + 1, vis, u :: rest => do
    TimeM.tick 2
    if isAccept u then
      pure true
    else
      let res ← scanNeighborsM edgeCost (adj u) vis rest
      dfsLoopM edgeCost adj isAccept fuel res.1 res.2

/-- Executable timed reachability check: decides whether some vertex `v` with `isAccept v = true`
is reachable from `init` in the directed graph `(Fin N, adj)`, charging `N` ticks to initialize
the visited array plus the worklist loop cost. -/
def reachAcceptM {N : ℕ} (edgeCost : ℕ) (adj : Fin N → List (Fin N))
    (isAccept : Fin N → Bool) (init : Fin N) : TimeM ℕ Bool := do
  TimeM.tick N
  let vis₀ := (Vector.replicate N false).set init.1 true
  dfsLoopM edgeCost adj isAccept N vis₀ [init]

private theorem scanNeighborsM_time {N : ℕ} (edgeCost : ℕ) (nbrs : List (Fin N))
    (vis : Vector Bool N) (stack : List (Fin N)) :
    (scanNeighborsM edgeCost nbrs vis stack).time = edgeCost * nbrs.length := by
  induction nbrs generalizing vis stack with
  | nil => simp [scanNeighborsM]
  | cons v rest ih =>
    simp only [scanNeighborsM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · rw [ih]
      ring
    · rw [ih]
      ring

private theorem dfsLoopM_time_le {N : ℕ} (edgeCost maxDeg : ℕ) (adj : Fin N → List (Fin N))
    (hDeg : ∀ u : Fin N, (adj u).length ≤ maxDeg) (isAccept : Fin N → Bool)
    (fuel : ℕ) (vis : Vector Bool N) (stack : List (Fin N)) :
    (dfsLoopM edgeCost adj isAccept fuel vis stack).time ≤ fuel * (2 + edgeCost * maxDeg) := by
  induction fuel generalizing vis stack with
  | zero =>
    cases stack <;> simp [dfsLoopM]
  | succ fuel ih =>
    cases stack with
    | nil =>
      simp [dfsLoopM]
    | cons u rest =>
      simp only [dfsLoopM, TimeM.time_bind, TimeM.time_tick]
      split_ifs
      · simp only [TimeM.time_pure, Nat.add_zero]
        have h1 : 2 ≤ 2 + edgeCost * maxDeg := Nat.le_add_right 2 _
        have h2 : 2 + edgeCost * maxDeg ≤ (fuel + 1) * (2 + edgeCost * maxDeg) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
        exact h1.trans h2
      · simp only [TimeM.time_bind, scanNeighborsM_time]
        have hEdge : edgeCost * (adj u).length ≤ edgeCost * maxDeg :=
          Nat.mul_le_mul_left edgeCost (hDeg u)
        have hRec := ih (scanNeighborsM edgeCost (adj u) vis rest).ret.1
          (scanNeighborsM edgeCost (adj u) vis rest).ret.2
        calc
          2 + (edgeCost * (adj u).length +
              (dfsLoopM edgeCost adj isAccept fuel _ _).time)
            ≤ 2 + (edgeCost * maxDeg + fuel * (2 + edgeCost * maxDeg)) := by omega
          _ = (fuel + 1) * (2 + edgeCost * maxDeg) := by ring

/-- Exact linear time bound for `reachAcceptM`:
`time ≤ N · (3 + edgeCost · maxDeg)`. -/
theorem reachAcceptM_time_le {N : ℕ} (edgeCost maxDeg : ℕ) (adj : Fin N → List (Fin N))
    (hDeg : ∀ u : Fin N, (adj u).length ≤ maxDeg) (isAccept : Fin N → Bool) (init : Fin N) :
    (reachAcceptM edgeCost adj isAccept init).time ≤ N * (3 + edgeCost * maxDeg) := by
  simp only [reachAcceptM, TimeM.time_bind, TimeM.time_tick]
  have hLoop := dfsLoopM_time_le edgeCost maxDeg adj hDeg isAccept N
    ((Vector.replicate N false).set init.1 true) [init]
  calc
    N + (dfsLoopM edgeCost adj isAccept N _ [init]).time
      ≤ N + N * (2 + edgeCost * maxDeg) := Nat.add_le_add_left hLoop N
    _ = N * (3 + edgeCost * maxDeg) := by ring

private def unvisitedFinset {N : ℕ} (vis : Vector Bool N) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N ↦ vis[v.1] = false

private theorem vec_getElem_set_ne_fin {N : ℕ} (vis : Vector Bool N) {v x : Fin N} (h : x ≠ v) :
    (vis.set v.1 true)[x.1] = vis[x.1] := by
  have hne : v.1 ≠ x.1 := fun hEq ↦ h (Fin.ext hEq.symm)
  simp [hne]

private theorem unvisitedFinset_set_true {N : ℕ} (vis : Vector Bool N) (v : Fin N) :
    unvisitedFinset (vis.set v.1 true) = (unvisitedFinset vis).erase v := by
  ext x
  simp only [unvisitedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hxv : x = v
  · subst hxv
    simp
  · simp [hxv, vec_getElem_set_ne_fin vis hxv]

private theorem card_unvisitedFinset_set_true {N : ℕ} (vis : Vector Bool N) (v : Fin N)
    (hv : vis[v.1] = false) :
    (unvisitedFinset (vis.set v.1 true)).card + 1 = (unvisitedFinset vis).card := by
  rw [unvisitedFinset_set_true]
  have hmem : v ∈ unvisitedFinset vis := by
    simp [unvisitedFinset, hv]
  exact Finset.card_erase_add_one hmem

private theorem scanNeighborsM_mono {N : ℕ} (edgeCost : ℕ) (l : List (Fin N))
    (vs : Vector Bool N) (st : List (Fin N)) (z : Fin N) (hz : vs[z.1] = true) :
    (scanNeighborsM edgeCost l vs st).ret.1[z.1] = true := by
  induction l generalizing vs st with
  | nil => exact hz
  | cons a as ih =>
    simp only [scanNeighborsM, TimeM.ret_bind]
    split_ifs
    · exact ih vs st hz
    · apply ih
      by_cases hza : z = a
      · subst hza; simp
      · rw [vec_getElem_set_ne_fin vs hza]
        exact hz

private structure DfsInv {N : ℕ} (adj : Fin N → List (Fin N))
    (isAccept : Fin N → Bool) (init : Fin N)
    (vis : Vector Bool N) (stack : List (Fin N)) : Prop where
  init_vis : vis[init.1] = true
  stack_vis : ∀ x ∈ stack, vis[x.1] = true
  vis_reach : ∀ x : Fin N, vis[x.1] = true → Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init x
  closed : ∀ x : Fin N, vis[x.1] = true → x ∉ stack → ∀ y ∈ adj x, vis[y.1] = true
  no_accept : ∀ x : Fin N, vis[x.1] = true → x ∉ stack → isAccept x = false

private theorem scanNeighborsM_spec {N : ℕ} (edgeCost : ℕ) (adj : Fin N → List (Fin N))
    (isAccept : Fin N → Bool) (init u : Fin N)
    (huReach : Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init u)
    (nbrs : List (Fin N)) (hNbrs : ∀ v ∈ nbrs, v ∈ adj u)
    (vis : Vector Bool N) (stack : List (Fin N))
    (hInit : vis[init.1] = true)
    (hStack : ∀ x ∈ stack, vis[x.1] = true)
    (hReach : ∀ x : Fin N, vis[x.1] = true → Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init x)
    (hClosed : ∀ x : Fin N, vis[x.1] = true → x ∉ stack → x ≠ u → ∀ y ∈ adj x, vis[y.1] = true)
    (hNoAcc : ∀ x : Fin N, vis[x.1] = true → x ∉ stack → isAccept x = false) :
    let res := (scanNeighborsM edgeCost nbrs vis stack).ret
    res.1[init.1] = true ∧
    (∀ x ∈ res.2, res.1[x.1] = true) ∧
    (∀ x : Fin N, res.1[x.1] = true → Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init x) ∧
    (∀ x : Fin N, res.1[x.1] = true → x ∉ res.2 → x ≠ u → ∀ y ∈ adj x, res.1[y.1] = true) ∧
    (∀ x : Fin N, res.1[x.1] = true → x ∉ res.2 → isAccept x = false) ∧
    (∀ v ∈ nbrs, res.1[v.1] = true) ∧
    (unvisitedFinset res.1).card + res.2.length = (unvisitedFinset vis).card + stack.length := by
  induction nbrs generalizing vis stack with
  | nil =>
    exact ⟨hInit, hStack, hReach, hClosed, hNoAcc, fun _ h ↦ (by cases h), rfl⟩
  | cons v rest ih =>
    have hvAdj : v ∈ adj u := hNbrs v (by simp)
    have hRestAdj : ∀ w ∈ rest, w ∈ adj u := fun w hw ↦ hNbrs w (by simp [hw])
    simp only [scanNeighborsM, TimeM.ret_bind]
    split_ifs with hvVis
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih hRestAdj vis stack hInit hStack hReach hClosed hNoAcc
      refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwRest
      · exact scanNeighborsM_mono edgeCost rest vis stack w hvVis
      · exact h6 w hwRest
    · have hvFalse : vis[v.1] = false := Bool.eq_false_iff.mpr hvVis
      let vis₁ := vis.set v.1 true
      have hMonoStep : ∀ x : Fin N, vis[x.1] = true → vis₁[x.1] = true := by
        intro x hx
        by_cases hxv : x = v
        · subst hxv; simp [vis₁]
        · simpa [vis₁, vec_getElem_set_ne_fin vis hxv] using hx
      have hInit₁ : vis₁[init.1] = true := hMonoStep init hInit
      have hStack₁ : ∀ x ∈ v :: stack, vis₁[x.1] = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxS
        · simp [vis₁]
        · exact hMonoStep x (hStack x hxS)
      have hReach₁ : ∀ x : Fin N, vis₁[x.1] = true →
          Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init x := by
        intro x hx
        by_cases hxv : x = v
        · subst hxv
          exact Relation.ReflTransGen.tail huReach hvAdj
        · rw [show vis₁[x.1] = vis[x.1] from vec_getElem_set_ne_fin vis hxv] at hx
          exact hReach x hx
      have hClosed₁ : ∀ x : Fin N, vis₁[x.1] = true → x ∉ v :: stack → x ≠ u →
          ∀ y ∈ adj x, vis₁[y.1] = true := by
        intro x hx hxNot hxu y hy
        have hxv : x ≠ v := fun h ↦ hxNot (by simp [h])
        have hxNotS : x ∉ stack := fun h ↦ hxNot (by simp [h])
        rw [show vis₁[x.1] = vis[x.1] from vec_getElem_set_ne_fin vis hxv] at hx
        exact hMonoStep y (hClosed x hx hxNotS hxu y hy)
      have hNoAcc₁ : ∀ x : Fin N, vis₁[x.1] = true → x ∉ v :: stack → isAccept x = false := by
        intro x hx hxNot
        have hxv : x ≠ v := fun h ↦ hxNot (by simp [h])
        have hxNotS : x ∉ stack := fun h ↦ hxNot (by simp [h])
        rw [show vis₁[x.1] = vis[x.1] from vec_getElem_set_ne_fin vis hxv] at hx
        exact hNoAcc x hx hxNotS
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih hRestAdj vis₁ (v :: stack) hInit₁ hStack₁ hReach₁ hClosed₁ hNoAcc₁
      have hCard : (unvisitedFinset vis₁).card + (v :: stack).length =
          (unvisitedFinset vis).card + stack.length := by
        have hDrop : (unvisitedFinset vis₁).card + 1 = (unvisitedFinset vis).card :=
          card_unvisitedFinset_set_true vis v hvFalse
        simp only [List.length_cons]
        omega
      refine ⟨h1, h2, h3, h4, h5, ?_, h7.trans hCard⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwRest
      · exact scanNeighborsM_mono edgeCost rest vis₁ (w :: stack) w (by simp [vis₁])
      · exact h6 w hwRest

private theorem dfsLoopM_correct {N : ℕ} (edgeCost : ℕ) (adj : Fin N → List (Fin N))
    (isAccept : Fin N → Bool) (init : Fin N)
    (fuel : ℕ) (vis : Vector Bool N) (stack : List (Fin N))
    (hInv : DfsInv adj isAccept init vis stack)
    (hFuel : (unvisitedFinset vis).card + stack.length ≤ fuel) :
    (dfsLoopM edgeCost adj isAccept fuel vis stack).ret = true ↔
      ∃ v : Fin N, Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init v ∧ isAccept v = true := by
  induction fuel generalizing vis stack with
  | zero =>
    have hStackNil : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hStackNil
    simp only [dfsLoopM, TimeM.ret_pure, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v hReach
    have hvVis : vis[v.1] = true := by
      induction hReach with
      | refl => exact hInv.init_vis
      | @tail a b _ hab iha => exact hInv.closed a iha (by simp) b hab
    have hvFalse := hInv.no_accept v hvVis (by simp)
    simp [hvFalse]
  | succ fuel ih =>
    cases stack with
    | nil =>
      simp only [dfsLoopM, TimeM.ret_pure, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro v hReach
      have hvVis : vis[v.1] = true := by
        induction hReach with
        | refl => exact hInv.init_vis
        | @tail a b _ hab iha => exact hInv.closed a iha (by simp) b hab
      have hvFalse := hInv.no_accept v hvVis (by simp)
      simp [hvFalse]
    | cons u rest =>
      simp only [dfsLoopM, TimeM.ret_bind]
      have huVis : vis[u.1] = true := hInv.stack_vis u (by simp)
      have huReach : Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init u :=
        hInv.vis_reach u huVis
      split_ifs with huAcc
      · simp only [TimeM.ret_pure, true_iff]
        exact ⟨u, huReach, huAcc⟩
      · have huFalse : isAccept u = false := Bool.eq_false_iff.mpr huAcc
        have hStackRest : ∀ x ∈ rest, vis[x.1] = true := fun x hx ↦
          hInv.stack_vis x (by simp [hx])
        have hClosedRest : ∀ x : Fin N, vis[x.1] = true → x ∉ rest → x ≠ u →
            ∀ y ∈ adj x, vis[y.1] = true := fun x hx hxNot hxu ↦
          hInv.closed x hx (by simp [hxNot, hxu])
        have hNoAccRest : ∀ x : Fin N, vis[x.1] = true → x ∉ rest → isAccept x = false := by
          intro x hx hxNot
          by_cases hxu : x = u
          · subst hxu; exact huFalse
          · exact hInv.no_accept x hx (by simp [hxNot, hxu])
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          scanNeighborsM_spec edgeCost adj isAccept init u huReach (adj u) (fun _ h ↦ h)
            vis rest hInv.init_vis hStackRest hInv.vis_reach hClosedRest hNoAccRest
        have hClosed' : ∀ x : Fin N,
            (scanNeighborsM edgeCost (adj u) vis rest).ret.1[x.1] = true →
            x ∉ (scanNeighborsM edgeCost (adj u) vis rest).ret.2 →
            ∀ y ∈ adj x, (scanNeighborsM edgeCost (adj u) vis rest).ret.1[y.1] = true := by
          intro x hx hxNot y hy
          by_cases hxu : x = u
          · subst hxu; exact h6 y hy
          · exact h4 x hx hxNot hxu y hy
        have hInv' : DfsInv adj isAccept init
            (scanNeighborsM edgeCost (adj u) vis rest).ret.1
            (scanNeighborsM edgeCost (adj u) vis rest).ret.2 :=
          ⟨h1, h2, h3, hClosed', h5⟩
        have hFuel' : (unvisitedFinset (scanNeighborsM edgeCost (adj u) vis rest).ret.1).card +
            (scanNeighborsM edgeCost (adj u) vis rest).ret.2.length ≤ fuel := by
          simp only [List.length_cons] at hFuel
          omega
        exact ih _ _ hInv' hFuel'

/-- Soundness and completeness of `reachAcceptM`: it returns `true` iff some accepting vertex
is reachable from `init`. -/
theorem reachAcceptM_correct {N : ℕ} (edgeCost : ℕ) (adj : Fin N → List (Fin N))
    (isAccept : Fin N → Bool) (init : Fin N) :
    (reachAcceptM edgeCost adj isAccept init).ret = true ↔
      ∃ v : Fin N, Relation.ReflTransGen (fun a b ↦ b ∈ adj a) init v ∧ isAccept v = true := by
  simp only [reachAcceptM, TimeM.ret_bind]
  let vis₀ := (Vector.replicate N false).set init.1 true
  have hInv₀ : DfsInv adj isAccept init vis₀ [init] := by
    refine ⟨by simp [vis₀], ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      simp [vis₀]
    · intro x hx
      by_cases hxi : x = init
      · subst hxi; exact Relation.ReflTransGen.refl
      · rw [show vis₀[x.1] = (Vector.replicate N false)[x.1] from
          vec_getElem_set_ne_fin (Vector.replicate N false) hxi] at hx
        simp at hx
    · intro x hx hxNot
      have hxi : x ≠ init := fun h ↦ hxNot (by simp [h])
      rw [show vis₀[x.1] = (Vector.replicate N false)[x.1] from
        vec_getElem_set_ne_fin (Vector.replicate N false) hxi] at hx
      simp at hx
    · intro x hx hxNot
      have hxi : x ≠ init := fun h ↦ hxNot (by simp [h])
      rw [show vis₀[x.1] = (Vector.replicate N false)[x.1] from
        vec_getElem_set_ne_fin (Vector.replicate N false) hxi] at hx
      simp at hx
  have hFuel₀ : (unvisitedFinset vis₀).card + ([init] : List (Fin N)).length ≤ N := by
    have hDrop : (unvisitedFinset vis₀).card + 1 =
        (unvisitedFinset (Vector.replicate N false)).card :=
      card_unvisitedFinset_set_true (Vector.replicate N false) init (by simp)
    have hAll : (unvisitedFinset (Vector.replicate N false)).card = N := by
      have hEq : unvisitedFinset (Vector.replicate N false) = Finset.univ := by
        ext x; simp [unvisitedFinset]
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    rw [hAll] at hDrop
    simp only [List.length_singleton]
    omega
  exact dfsLoopM_correct edgeCost adj isAccept init N vis₀ [init] hInv₀ hFuel₀

/-! ### Computable Indexing of Product States -/

/-- Computable mixed-radix bijection `(Fin n → Fin a) ≃ Fin (a ^ n)`. -/
def finFunEquiv : (n a : ℕ) → (Fin n → Fin a) ≃ Fin (a ^ n)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ by
        have hx : x.1 < 1 := by simpa [Nat.pow_zero] using x.isLt
        exact Fin.ext (by dsimp only; omega) }
  | n + 1, a =>
    let splitEquiv : (Fin (n + 1) → Fin a) ≃ (Fin n → Fin a) × Fin a :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last n))
        invFun := fun p i ↦ if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.1 < n
          · simp [h]
          · have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [hi]
        right_inv := fun ⟨g, x⟩ ↦ Prod.ext
          (funext fun i ↦ by simp [i.isLt])
          (by simp) }
    (splitEquiv.trans ((finFunEquiv n a).prodCongr (Equiv.refl (Fin a)))).trans finProdFinEquiv

/-- Computable bijection `ProdState (Fin a) (Fin b) (Fin c) n ≃ Fin (a ^ n * b * c)`. -/
def prodStateEquiv (n a b c : ℕ) : ProdState (Fin a) (Fin b) (Fin c) n ≃ Fin (a ^ n * b * c) :=
  ((finFunEquiv n a).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_assoc (a ^ n) b c).symm))

/-! ### Computable Adjacency List and Timed Product-Automaton Emptiness Check -/

/-- Explicit outgoing adjacency list of a state in the indexed product automaton:
`k` synchronous letter transitions followed by at most `n · k` asynchronous `ε`-transitions. -/
def prodAdj {n k a b c : ℕ} (obs : Fin n → Set (Fin k)) [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    (v : Fin (a ^ n * b * c)) : List (Fin (a ^ n * b * c)) :=
  let e := prodStateEquiv n a b c
  let q := e.symm v
  let letterNbrs := (List.finRange k).map fun sym ↦
    e (fun i ↦ if sym ∈ obs i then A.step (q.1 i) sym else q.1 i,
      B.step q.2.1 sym, C.step q.2.2 sym)
  let epsNbrs := (List.finRange n).flatMap fun i ↦
    (List.finRange k).filterMap fun sym ↦
      if sym ∈ obs i then none
      else some (e (Function.update q.1 i (A.step (q.1 i) sym), q.2))
  letterNbrs ++ epsNbrs

/-- Computable accepting predicate on `Fin (a ^ n * b * c)` for the product automaton. -/
def prodAcceptBool {n k a b c : ℕ}
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] [DecidablePred (· ∈ C.accept)]
    (v : Fin (a ^ n * b * c)) : Bool :=
  let q := (prodStateEquiv n a b c).symm v
  (List.finRange n).all (fun i ↦ decide (q.1 i ∈ A.accept)) &&
    decide (q.2.1 ∈ B.accept) && decide (q.2.2 ∈ C.accept)

private theorem list_sum_le_length_mul {l : List ℕ} {bound : ℕ} (h : ∀ x ∈ l, x ≤ bound) :
    l.sum ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : a ≤ bound := h a (by simp)
    have hrest := ih (fun x hx ↦ h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    calc
      a + rest.sum ≤ bound + rest.length * bound := Nat.add_le_add ha hrest
      _ = (rest.length + 1) * bound := by ring

private theorem length_prodAdj_le {n k a b c : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    (v : Fin (a ^ n * b * c)) :
    (prodAdj obs A B C v).length ≤ (n + 1) * k := by
  unfold prodAdj
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hSum : ((List.finRange n).map fun i ↦
      ((List.finRange k).filterMap fun sym ↦
        if sym ∈ obs i then none
        else some (prodStateEquiv n a b c
          (Function.update ((prodStateEquiv n a b c).symm v).1 i
            (A.step (((prodStateEquiv n a b c).symm v).1 i) sym),
          ((prodStateEquiv n a b c).symm v).2))).length).sum ≤ n * k := by
    have hEach : ∀ l ∈ (List.finRange n).map (fun i ↦
        ((List.finRange k).filterMap fun sym ↦
          if sym ∈ obs i then none
          else some (prodStateEquiv n a b c
            (Function.update ((prodStateEquiv n a b c).symm v).1 i
              (A.step (((prodStateEquiv n a b c).symm v).1 i) sym),
            ((prodStateEquiv n a b c).symm v).2))).length), l ≤ k := by
      intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact (List.length_filterMap_le _ _).trans (by simp)
    have hBound := list_sum_le_length_mul hEach
    simpa [List.length_map, List.length_finRange] using hBound
  calc
    k + _ ≤ k + n * k := Nat.add_le_add_left hSum k
    _ = (n + 1) * k := by ring

private theorem mem_prodAdj_iff {n k a b c : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    (v w : Fin (a ^ n * b * c)) :
    w ∈ prodAdj obs A B C v ↔
      prodStep obs A B C ((prodStateEquiv n a b c).symm v) ((prodStateEquiv n a b c).symm w) := by
  let e := prodStateEquiv n a b c
  unfold prodAdj
  rw [List.mem_append, List.mem_map, List.mem_flatMap, prodStep_iff]
  classical
  constructor
  · rintro (⟨sym, _, rfl⟩ | ⟨i, _, hw⟩)
    · left
      refine ⟨sym, ?_⟩
      rw [Equiv.symm_apply_apply]
      congr 1
      funext i
      by_cases h : sym ∈ obs i <;> simp [h]
    · rw [List.mem_filterMap] at hw
      obtain ⟨sym, _, hSome⟩ := hw
      by_cases hMem : sym ∈ obs i
      · simp [hMem] at hSome
      · simp only [hMem, ↓reduceIte, Option.some.injEq] at hSome
        right
        refine ⟨i, sym, hMem, ?_⟩
        rw [← hSome, Equiv.symm_apply_apply]
  · rintro (⟨sym, hEq⟩ | ⟨i, sym, hNotMem, hEq⟩)
    · left
      refine ⟨sym, List.mem_finRange sym, ?_⟩
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, hEq]
      congr 1
      funext i
      by_cases h : sym ∈ obs i <;> simp [h]
    · right
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨sym, List.mem_finRange sym, ?_⟩
      simp only [hNotMem, ↓reduceIte]
      congr 1
      apply e.symm.injective
      rw [Equiv.symm_apply_apply, hEq]

private theorem prodAcceptBool_iff {n k a b c : ℕ}
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] [DecidablePred (· ∈ C.accept)]
    (v : Fin (a ^ n * b * c)) :
    prodAcceptBool A B C v = true ↔ prodAccept A B C ((prodStateEquiv n a b c).symm v) := by
  unfold prodAcceptBool
  rw [prodAccept_iff]
  simp [List.mem_finRange, and_assoc]

private theorem reflTransGen_map_equiv {α β : Type*} (e : α ≃ β)
    {r : α → α → Prop} {s : β → β → Prop}
    (hRel : ∀ x y, s x y ↔ r (e.symm x) (e.symm y)) {x y : β} :
    Relation.ReflTransGen s x y ↔ Relation.ReflTransGen r (e.symm x) (e.symm y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih => exact Relation.ReflTransGen.tail ih ((hRel _ _).mp hStep)
  · intro h
    have h' : ∀ u v, Relation.ReflTransGen r u v → Relation.ReflTransGen s (e u) (e v) := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hpq ihp =>
        refine Relation.ReflTransGen.tail ihp ((hRel (e p) (e q)).mpr ?_)
        simpa using hpq
    simpa using h' (e.symm x) (e.symm y) h

/-- Timed product-automaton nonemptiness check charging `n + 3` ticks per edge (one lookup per
coordinate of the `(n + 2)`-tuple state plus visited-table check). -/
def reachAcceptProdM {n k a b c : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] [DecidablePred (· ∈ C.accept)] :
    TimeM ℕ Bool :=
  reachAcceptM (n + 3) (prodAdj obs A B C) (prodAcceptBool A B C)
    (prodStateEquiv n a b c (prodInit A B C))

private theorem reachAcceptProdM_correct {n k a b c : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] [DecidablePred (· ∈ C.accept)] :
    (reachAcceptProdM obs A B C).ret = true ↔
      ∃ q : ProdState (Fin a) (Fin b) (Fin c) n,
        Relation.ReflTransGen (prodStep obs A B C) (prodInit A B C) q ∧ prodAccept A B C q := by
  unfold reachAcceptProdM
  rw [reachAcceptM_correct]
  let e := prodStateEquiv n a b c
  constructor
  · rintro ⟨v, hReach, hAcc⟩
    have hR := (reflTransGen_map_equiv e (mem_prodAdj_iff obs A B C)).mp hReach
    rw [Equiv.symm_apply_apply] at hR
    exact ⟨e.symm v, hR, (prodAcceptBool_iff A B C v).mp hAcc⟩
  · rintro ⟨q, hReach, hAcc⟩
    refine ⟨e q, ?_, ?_⟩
    · rw [reflTransGen_map_equiv e (mem_prodAdj_iff obs A B C)]
      simpa [e] using hReach
    · rw [prodAcceptBool_iff]
      simpa [e] using hAcc

private theorem reachAcceptProdM_time_le {n k a b c : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A : DFA (Fin k) (Fin a)) (B : DFA (Fin k) (Fin b)) (C : DFA (Fin k) (Fin c))
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ B.accept)] [DecidablePred (· ∈ C.accept)] :
    (reachAcceptProdM obs A B C).time ≤
      a ^ n * b * c * (3 + (n + 3) * ((n + 1) * k)) :=
  reachAcceptM_time_le (n + 3) ((n + 1) * k) (prodAdj obs A B C)
    (length_prodAdj_le obs A B C) (prodAcceptBool A B C) _

/-! ### Indexed Difference DFA and Timed OCT Decision Procedure -/

/-- Reindexed difference DFA `A_L ∩ A_Kᶜ` with state set `Fin (p * m)`. -/
def diffDFAFin {k m p : ℕ} (A_L : DFA (Fin k) (Fin p)) (A_K : DFA (Fin k) (Fin m)) :
    DFA (Fin k) (Fin (p * m)) :=
  DFA.reindex finProdFinEquiv (diffDFA A_L A_K)

private theorem accepts_diffDFAFin {k m p : ℕ}
    (A_L : DFA (Fin k) (Fin p)) (A_K : DFA (Fin k) (Fin m)) :
    (diffDFAFin A_L A_K).accepts = A_L.accepts \ A_K.accepts := by
  rw [diffDFAFin, DFA.accepts_reindex, accepts_diffDFA]

/-- Decidable acceptance predicate for the complement of a DFA with decidable acceptance. -/
local instance instDecComplAccept {α Q : Type*} (M : DFA α Q) [DecidablePred (· ∈ M.accept)] :
    DecidablePred (· ∈ Mᶜ.accept) := fun q ↦
  decidable_of_iff (q ∉ M.accept) (by rw [DFA.compl_def]; rfl)

/-- Decidable acceptance predicate for the indexed difference DFA `diffDFAFin A_L A_K`. -/
local instance instDecDiffDFAFinAccept {k m p : ℕ}
    (A_L : DFA (Fin k) (Fin p)) (A_K : DFA (Fin k) (Fin m))
    [DecidablePred (· ∈ A_L.accept)] [DecidablePred (· ∈ A_K.accept)] :
    DecidablePred (· ∈ (diffDFAFin A_L A_K).accept) := fun q ↦
  decidable_of_iff
    ((finProdFinEquiv.symm q).1 ∈ A_L.accept ∧ (finProdFinEquiv.symm q).2 ∉ A_K.accept)
    (by
      rw [← mem_diffDFA_accept_iff A_L A_K]
      rfl)

/-- Explicit complexity constant `C(n, k)` for `decideOCTM`, depending only on the number of
agents `n` and alphabet cardinality `k`. -/
def octTimeConst (n k : ℕ) : ℕ :=
  2 * (3 + (n + 3) * ((n + 1) * k)) + 1

/-- Computable timed decision algorithm for `OCT` on indexed DFAs `A_K` (`m` states) and `A_L`
(`p` states) over alphabet `Fin k` (`main.tex:549-581`). -/
def decideOCTM {n k m p : ℕ} (obs : Fin n → Set (Fin k)) [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA (Fin k) (Fin m)) (A_L : DFA (Fin k) (Fin p))
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)] : TimeM ℕ Bool := do
  let A_diff := diffDFAFin A_L A_K
  let bad1 ← reachAcceptProdM obs A_K A_L A_Kᶜ
  let bad2 ← reachAcceptProdM obs A_diff A_L A_diffᶜ
  TimeM.tick 1
  pure (!bad1 && !bad2)

/-- Correctness of `decideOCTM`: assuming `A_K.accepts ≤ A_L.accepts`, `decideOCTM` returns
`true` if and only if `OCT obs A_K.accepts A_L.accepts` holds. -/
theorem decideOCTM_correct {n k m p : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA (Fin k) (Fin m)) (A_L : DFA (Fin k) (Fin p))
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)]
    (hKL : A_K.accepts ≤ A_L.accepts) :
    (decideOCTM obs A_K A_L).ret = true ↔ OCT obs A_K.accepts A_L.accepts := by
  let A_diff := diffDFAFin A_L A_K
  change (!(reachAcceptProdM obs A_K A_L A_Kᶜ).ret &&
      !(reachAcceptProdM obs A_diff A_L A_diffᶜ).ret) = true ↔
    OCT obs A_K.accepts A_L.accepts
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq,
    reachAcceptProdM_correct, reachAcceptProdM_correct,
    oct_iff_langoct obs hKL, langoct_iff,
    cond1_subset_iff_no_reach obs A_K A_L]
  have hCond2 :
      ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) (A_L.accepts \ A_K.accepts))) ∩
          A_L.accepts ⊆ A_L.accepts \ A_K.accepts) ↔
        ¬ ∃ q : ProdState (Fin (p * m)) (Fin p) (Fin (p * m)) n,
          Relation.ReflTransGen (prodStep obs A_diff A_L A_diffᶜ)
            (prodInit A_diff A_L A_diffᶜ) q ∧
          prodAccept A_diff A_L A_diffᶜ q := by
    rw [exists_prodReach_accept_iff]
    simp only [DFA.accepts_compl, A_diff, accepts_diffDFAFin]
    constructor
    · rintro hSub ⟨w, hInter, hL, hNotDiff⟩
      exact hNotDiff (hSub ⟨Set.mem_iInter.mpr hInter, hL⟩)
    · intro hNo w ⟨hInter, hL⟩
      by_contra hNotDiff
      exact hNo ⟨w, Set.mem_iInter.mp hInter, hL, hNotDiff⟩
  rw [hCond2]

/-- Explicit `O(p^(n + 2) · m^(n + 1))` running-time bound for `decideOCTM`
(Theorem 6, `thm_OCT-poly-time`, `main.tex:549-581`). -/
theorem decideOCTM_time_le {n k m p : ℕ} (obs : Fin n → Set (Fin k))
    [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA (Fin k) (Fin m)) (A_L : DFA (Fin k) (Fin p))
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)] :
    (decideOCTM obs A_K A_L).time ≤ octTimeConst n k * p ^ (n + 2) * m ^ (n + 1) := by
  let A_diff := diffDFAFin A_L A_K
  have hmPos : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) A_K.start.isLt
  have hpPos : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) A_L.start.isLt
  have hpPowPos : 1 ≤ p ^ (n + 1) := Nat.one_le_pow (n + 1) p hpPos
  have h1le : 1 ≤ p ^ (n + 2) * m ^ (n + 1) :=
    Nat.mul_pos (Nat.pow_pos hpPos) (Nat.pow_pos hmPos)
  have hT1 := reachAcceptProdM_time_le obs A_K A_L A_Kᶜ
  have hT2 := reachAcceptProdM_time_le obs A_diff A_L A_diffᶜ
  have hCard1 : m ^ n * p * m ≤ p ^ (n + 2) * m ^ (n + 1) := by
    have hEq1 : m ^ n * p * m = p * m ^ (n + 1) := by ring
    have hEq2 : p ^ (n + 2) * m ^ (n + 1) = p ^ (n + 1) * (p * m ^ (n + 1)) := by ring
    rw [hEq1, hEq2]
    exact Nat.le_mul_of_pos_left _ hpPowPos
  have hCard2 : (p * m) ^ n * p * (p * m) = p ^ (n + 2) * m ^ (n + 1) := by ring
  rw [hCard2] at hT2
  have hT1' : (reachAcceptProdM obs A_K A_L A_Kᶜ).time ≤
      p ^ (n + 2) * m ^ (n + 1) * (3 + (n + 3) * ((n + 1) * k)) :=
    hT1.trans (Nat.mul_le_mul_right _ hCard1)
  change (reachAcceptProdM obs A_K A_L A_Kᶜ).time +
      ((reachAcceptProdM obs A_diff A_L A_diffᶜ).time + (1 + 0)) ≤
    octTimeConst n k * p ^ (n + 2) * m ^ (n + 1)
  unfold octTimeConst
  have hSum : (reachAcceptProdM obs A_K A_L A_Kᶜ).time +
      ((reachAcceptProdM obs A_diff A_L A_diffᶜ).time + (1 + 0)) ≤
      p ^ (n + 2) * m ^ (n + 1) * (3 + (n + 3) * ((n + 1) * k)) +
      (p ^ (n + 2) * m ^ (n + 1) * (3 + (n + 3) * ((n + 1) * k)) +
        p ^ (n + 2) * m ^ (n + 1)) :=
    Nat.add_le_add hT1' (Nat.add_le_add hT2 (by simpa using h1le))
  calc
    (reachAcceptProdM obs A_K A_L A_Kᶜ).time +
        ((reachAcceptProdM obs A_diff A_L A_diffᶜ).time + (1 + 0))
      ≤ p ^ (n + 2) * m ^ (n + 1) * (3 + (n + 3) * ((n + 1) * k)) +
        (p ^ (n + 2) * m ^ (n + 1) * (3 + (n + 3) * ((n + 1) * k)) +
          p ^ (n + 2) * m ^ (n + 1)) := hSum
    _ = (2 * (3 + (n + 3) * ((n + 1) * k)) + 1) * p ^ (n + 2) * m ^ (n + 1) := by ring

/-- Computable `Decidable` instance for `OCT` on indexed DFAs `A_K` and `A_L` with
`A_K.accepts ≤ A_L.accepts`. -/
def decidableOCT {n k m p : ℕ} (obs : Fin n → Set (Fin k)) [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA (Fin k) (Fin m)) (A_L : DFA (Fin k) (Fin p))
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)]
    (hKL : A_K.accepts ≤ A_L.accepts) :
    Decidable (OCT obs A_K.accepts A_L.accepts) :=
  decidable_of_iff ((decideOCTM obs A_K A_L).ret = true) (decideOCTM_correct obs A_K A_L hKL)

/-! ### General Finite-Type Formulation of Theorem 6 (`thm_OCT-poly-time`) -/

private theorem oct_transport_alphabet {α β : Type*} {n : ℕ} (e : α ≃ β)
    (obs : Fin n → Set α) (K L : Language α) :
    OCT (fun i ↦ e.symm ⁻¹' obs i)
      (Language.preimage (List.map e.symm) K)
      (Language.preimage (List.map e.symm) L) ↔ OCT obs K L := by
  let mapSub : (i : Fin n) → (e.symm ⁻¹' obs i) ≃ obs i := fun i ↦
    { toFun := fun b ↦ ⟨e.symm b.1, b.2⟩
      invFun := fun a ↦ ⟨e a.1, by simp [a.2]⟩
      left_inv := fun ⟨b, _⟩ ↦ Subtype.ext (e.apply_symm_apply b)
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a) }
  have hProj : ∀ (i : Fin n) (w : List β),
      (proj (e.symm ⁻¹' obs i) w).map (mapSub i) = proj (obs i) (w.map e.symm) := by
    intro i w
    induction w with
    | nil => simp
    | cons b ws ih =>
      by_cases hb : e.symm b ∈ obs i
      · have hb' : b ∈ e.symm ⁻¹' obs i := hb
        rw [proj_cons_of_mem hb', List.map_cons, List.map_cons, proj_cons_of_mem hb, ih]
        rfl
      · have hb' : b ∉ e.symm ⁻¹' obs i := hb
        rw [proj_cons_of_notMem hb', List.map_cons, proj_cons_of_notMem hb, ih]
  have hProjEq : ∀ (i : Fin n) (w₁ w₂ : List β),
      proj (e.symm ⁻¹' obs i) w₁ = proj (e.symm ⁻¹' obs i) w₂ ↔
        proj (obs i) (w₁.map e.symm) = proj (obs i) (w₂.map e.symm) := by
    intro i w₁ w₂
    constructor
    · intro h
      rw [← hProj i w₁, ← hProj i w₂, h]
    · intro h
      rw [← hProj i w₁, ← hProj i w₂] at h
      exact List.map_injective_iff.mpr (mapSub i).injective h
  have hCanTell : ∀ (i : Fin n) (w : List β),
      CanTell (fun j ↦ e.symm ⁻¹' obs j)
        (Language.preimage (List.map e.symm) K)
        (Language.preimage (List.map e.symm) L) i w ↔
        CanTell obs K L i (w.map e.symm) := by
    intro i w
    rw [canTell_iff, canTell_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hwK ⟨ρ', hρ'LK, hP⟩ ↦ ?_, fun hwLK ⟨ρ', hρ'K, hP⟩ ↦ ?_⟩
      · refine h1 hwK ⟨ρ'.map e, ?_, ?_⟩
        · have hBack : (ρ'.map e).map e.symm = ρ' := by
            simp [List.map_map, Function.comp_def]
          exact ⟨by change (ρ'.map e).map e.symm ∈ L; rw [hBack]; exact hρ'LK.1,
            by change (ρ'.map e).map e.symm ∉ K; rw [hBack]; exact hρ'LK.2⟩
        · rw [hProjEq]
          simpa [List.map_map, Function.comp_def] using hP
      · refine h2 hwLK ⟨ρ'.map e, ?_, ?_⟩
        · change (ρ'.map e).map e.symm ∈ K
          simpa [List.map_map, Function.comp_def] using hρ'K
        · rw [hProjEq]
          simpa [List.map_map, Function.comp_def] using hP
    · rintro ⟨h1, h2⟩
      refine ⟨fun hwK ⟨ρ', hρ'LK, hP⟩ ↦ ?_, fun hwLK ⟨ρ', hρ'K, hP⟩ ↦ ?_⟩
      · exact h1 hwK ⟨ρ'.map e.symm, hρ'LK, (hProjEq i w ρ').mp hP⟩
      · exact h2 hwLK ⟨ρ'.map e.symm, hρ'K, (hProjEq i w ρ').mp hP⟩
  rw [oct_iff, oct_iff]
  constructor
  · intro h ρ hρL
    have hρ' : ρ.map e ∈ Language.preimage (List.map e.symm) L := by
      change (ρ.map e).map e.symm ∈ L
      simpa [List.map_map, Function.comp_def] using hρL
    obtain ⟨i, hi⟩ := h (ρ.map e) hρ'
    refine ⟨i, ?_⟩
    simpa [List.map_map, Function.comp_def] using (hCanTell i (ρ.map e)).mp hi
  · intro h w hwL
    obtain ⟨i, hi⟩ := h (w.map e.symm) hwL
    exact ⟨i, (hCanTell i w).mpr hi⟩

/-- Decidable acceptance predicate for a DFA transported along alphabet and state bijections. -/
local instance instDecComapReindexAccept {α β Q Q' : Type*} (eα : α ≃ β) (eQ : Q ≃ Q')
    (M : DFA α Q) [DecidablePred (· ∈ M.accept)] :
    DecidablePred (· ∈ ((M.comap eα.symm).reindex eQ).accept) := fun q ↦
  decidable_of_iff (eQ.symm q ∈ M.accept) (by simp [DFA.reindex, DFA.comap])

/-- Decidable subalphabet membership transported along an alphabet bijection. -/
local instance instDecPreimageObs {α β : Type*} {n : ℕ} (eα : α ≃ β)
    (obs : Fin n → Set α) [∀ i, DecidablePred (· ∈ obs i)] :
    ∀ i, DecidablePred (· ∈ eα.symm ⁻¹' obs i) := fun i a ↦
  decidable_of_iff (eα.symm a ∈ obs i) Iff.rfl

/-- Computable timed OCT decision procedure for arbitrary finite types equipped with indexing
bijections `eα : α ≃ Fin k`, `eK : Q_K ≃ Fin m`, `eL : Q_L ≃ Fin p`. -/
def decideOCTEquivM {α Q_K Q_L : Type*} {n k m p : ℕ}
    (eα : α ≃ Fin k) (eK : Q_K ≃ Fin m) (eL : Q_L ≃ Fin p)
    (obs : Fin n → Set α) [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA α Q_K) (A_L : DFA α Q_L)
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)] : TimeM ℕ Bool :=
  decideOCTM (fun i ↦ eα.symm ⁻¹' obs i)
    ((A_K.comap eα.symm).reindex eK)
    ((A_L.comap eα.symm).reindex eL)

/-- Correctness and explicit `octTimeConst n k · p^(n + 2) · m^(n + 1)` time bound for
`decideOCTEquivM`. -/
theorem decideOCTEquivM_spec {α Q_K Q_L : Type*} {n k m p : ℕ}
    (eα : α ≃ Fin k) (eK : Q_K ≃ Fin m) (eL : Q_L ≃ Fin p)
    (obs : Fin n → Set α) [∀ i, DecidablePred (· ∈ obs i)]
    (A_K : DFA α Q_K) (A_L : DFA α Q_L)
    [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)]
    (hKL : A_K.accepts ≤ A_L.accepts) :
    ((decideOCTEquivM eα eK eL obs A_K A_L).ret = true ↔
      OCT obs A_K.accepts A_L.accepts) ∧
    (decideOCTEquivM eα eK eL obs A_K A_L).time ≤
      octTimeConst n k * p ^ (n + 2) * m ^ (n + 1) := by
  let obs' : Fin n → Set (Fin k) := fun i ↦ eα.symm ⁻¹' obs i
  let A_K' : DFA (Fin k) (Fin m) := (A_K.comap eα.symm).reindex eK
  let A_L' : DFA (Fin k) (Fin p) := (A_L.comap eα.symm).reindex eL
  have hAccK : A_K'.accepts = Language.preimage (List.map eα.symm) A_K.accepts := by
    rw [DFA.accepts_reindex, DFA.accepts_comap]; rfl
  have hAccL : A_L'.accepts = Language.preimage (List.map eα.symm) A_L.accepts := by
    rw [DFA.accepts_reindex, DFA.accepts_comap]; rfl
  have hKL' : A_K'.accepts ≤ A_L'.accepts := by
    rw [hAccK, hAccL]
    intro w hw
    exact hKL hw
  constructor
  · change (decideOCTM obs' A_K' A_L').ret = true ↔ OCT obs A_K.accepts A_L.accepts
    rw [decideOCTM_correct obs' A_K' A_L' hKL', hAccK, hAccL,
      oct_transport_alphabet eα obs A_K.accepts A_L.accepts]
  · exact decideOCTM_time_le obs' A_K' A_L'

/-- Theorem 6 (`thm_OCT-poly-time`, `main.tex:549-554`): for any fixed finite alphabet `α` and
`n` agents, there is a constant `C` (independent of `m` and `p`) such that for any DFAs `A_K`
and `A_L` with `m = |Q_K|` and `p = |Q_L|` states and `L(A_K) ⊆ L(A_L)`, our executable
algorithm `decideOCTEquivM` decides `OCT obs L(A_K) L(A_L)` in time
`≤ C · p^(n + 2) · m^(n + 1)`. -/
theorem thm_oct_decidable_poly_time {α : Type*} [Fintype α] (n : ℕ)
    (obs : Fin n → Set α) [∀ i, DecidablePred (· ∈ obs i)] :
    ∃ C : ℕ, ∀ {Q_K Q_L : Type*} [Fintype Q_K] [Fintype Q_L]
      (eα : α ≃ Fin (Fintype.card α))
      (eK : Q_K ≃ Fin (Fintype.card Q_K))
      (eL : Q_L ≃ Fin (Fintype.card Q_L))
      (A_K : DFA α Q_K) (A_L : DFA α Q_L)
      [DecidablePred (· ∈ A_K.accept)] [DecidablePred (· ∈ A_L.accept)],
      A_K.accepts ≤ A_L.accepts →
        ((decideOCTEquivM eα eK eL obs A_K A_L).ret = true ↔
          OCT obs A_K.accepts A_L.accepts) ∧
        (decideOCTEquivM eα eK eL obs A_K A_L).time ≤
          C * (Fintype.card Q_L) ^ (n + 2) * (Fintype.card Q_K) ^ (n + 1) :=
  ⟨octTimeConst n (Fintype.card α),
    fun eα eK eL A_K A_L _ _ hKL ↦ decideOCTEquivM_spec eα eK eL obs A_K A_L hKL⟩

/-- Language-level decidability corollary of Theorem 6 (`thm_OCT-poly-time`): for regular
languages `K ≤ L` over a finite alphabet, `OCT` is decidable via finite DFA representations in
`O(p^(n + 2) · m^(n + 1))` time. -/
theorem oct_decidable_of_regular {α : Type*} [Fintype α] {n : ℕ}
    (obs : Fin n → Set α) {K L : Language α}
    (hK : K.IsRegular) (hL : L.IsRegular) (hKL : K ≤ L) :
    ∃ (Q_K Q_L : Type) (_ : Fintype Q_K) (_ : Fintype Q_L)
      (A_K : DFA α Q_K) (A_L : DFA α Q_L),
      A_K.accepts = K ∧ A_L.accepts = L ∧
      ∃ res : TimeM ℕ Bool,
        (res.ret = true ↔ OCT obs K L) ∧
        res.time ≤ octTimeConst n (Fintype.card α) *
          (Fintype.card Q_L) ^ (n + 2) * (Fintype.card Q_K) ^ (n + 1) := by
  classical
  obtain ⟨Q_K, _, A_K, hAK⟩ := hK
  obtain ⟨Q_L, _, A_L, hAL⟩ := hL
  obtain ⟨eα⟩ := Fintype.truncEquivFin α
  obtain ⟨eK⟩ := Fintype.truncEquivFin Q_K
  obtain ⟨eL⟩ := Fintype.truncEquivFin Q_L
  have hKL' : A_K.accepts ≤ A_L.accepts := by rw [hAK, hAL]; exact hKL
  obtain ⟨hCorr, hTime⟩ := decideOCTEquivM_spec eα eK eL obs A_K A_L hKL'
  rw [hAK, hAL] at hCorr
  exact ⟨Q_K, Q_L, inferInstance, inferInstance, A_K, A_L, hAK, hAL,
    decideOCTEquivM eα eK eL obs A_K A_L, hCorr, hTime⟩

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Plant DFA for the positive 2-agent non-vacuity witness over `Fin 2 = {0, 1}`:
accepts `L = 0⁺ ∪ 1⁺` (all nonempty homogeneous strings). States: `0` (start), `1` (one `0`),
`2` (`≥ 2` `0`s), `3` (one `1`), `4` (`≥ 2` `1`s), `5` (sink). -/
def posPlantDFA : DFA (Fin 2) (Fin 6) where
  step q sym :=
    match q.1, sym.1 with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 2
    | 2, 0 => 2
    | 3, 1 => 4
    | 4, 1 => 4
    | _, _ => 5
  start := 0
  accept := {1, 2, 3, 4}

/-- Specification DFA for the positive 2-agent non-vacuity witness:
accepts `K = 0^{≥ 2} ∪ 1^{≥ 2} ⊊ L`, so `L \ K = {[0], [1]}`. -/
def posSpecDFA : DFA (Fin 2) (Fin 6) where
  step := posPlantDFA.step
  start := 0
  accept := {2, 4}

/-- Two-agent subalphabets `obsPos 0 = {0}` and `obsPos 1 = {1}` on `Fin 2`. -/
def obsPos : Fin 2 → Set (Fin 2)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}

private theorem posPlantDFA_eval_eq (w : List (Fin 2)) :
    (posPlantDFA.eval w = 1 ↔ w = [0]) ∧
    (posPlantDFA.eval w = 2 ↔ w.length ≥ 2 ∧ ∀ x ∈ w, x = 0) ∧
    (posPlantDFA.eval w = 3 ↔ w = [1]) ∧
    (posPlantDFA.eval w = 4 ↔ w.length ≥ 2 ∧ ∀ x ∈ w, x = 1) := by
  have hFrom : ∀ (w : List (Fin 2)) (s : Fin 6),
      (s = 0 →
        (posPlantDFA.evalFrom s w = 1 ↔ w = [0]) ∧
        (posPlantDFA.evalFrom s w = 2 ↔ w.length ≥ 2 ∧ ∀ x ∈ w, x = 0) ∧
        (posPlantDFA.evalFrom s w = 3 ↔ w = [1]) ∧
        (posPlantDFA.evalFrom s w = 4 ↔ w.length ≥ 2 ∧ ∀ x ∈ w, x = 1)) ∧
      (s = 1 →
        (posPlantDFA.evalFrom s w = 1 ↔ w = []) ∧
        (posPlantDFA.evalFrom s w = 2 ↔ w.length ≥ 1 ∧ ∀ x ∈ w, x = 0) ∧
        posPlantDFA.evalFrom s w ≠ 3 ∧ posPlantDFA.evalFrom s w ≠ 4) ∧
      (s = 2 →
        posPlantDFA.evalFrom s w ≠ 1 ∧
        (posPlantDFA.evalFrom s w = 2 ↔ ∀ x ∈ w, x = 0) ∧
        posPlantDFA.evalFrom s w ≠ 3 ∧ posPlantDFA.evalFrom s w ≠ 4) ∧
      (s = 3 →
        posPlantDFA.evalFrom s w ≠ 1 ∧ posPlantDFA.evalFrom s w ≠ 2 ∧
        (posPlantDFA.evalFrom s w = 3 ↔ w = []) ∧
        (posPlantDFA.evalFrom s w = 4 ↔ w.length ≥ 1 ∧ ∀ x ∈ w, x = 1)) ∧
      (s = 4 →
        posPlantDFA.evalFrom s w ≠ 1 ∧ posPlantDFA.evalFrom s w ≠ 2 ∧
        posPlantDFA.evalFrom s w ≠ 3 ∧
        (posPlantDFA.evalFrom s w = 4 ↔ ∀ x ∈ w, x = 1)) ∧
      (s = 5 → posPlantDFA.evalFrom s w = 5) := by
    intro w
    induction w with
    | nil =>
      intro s
      refine ⟨fun hs ↦ by subst hs; simp [DFA.evalFrom_nil],
        fun hs ↦ by subst hs; simp [DFA.evalFrom_nil],
        fun hs ↦ by subst hs; simp [DFA.evalFrom_nil],
        fun hs ↦ by subst hs; simp [DFA.evalFrom_nil],
        fun hs ↦ by subst hs; simp [DFA.evalFrom_nil],
        fun hs ↦ by subst hs; simp [DFA.evalFrom_nil]⟩
    | cons a ws ih =>
      intro s
      have haCases : a = 0 ∨ a = 1 := by
        rcases a with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
      · subst hs
        rcases haCases with rfl | rfl
        · have h1 := (ih 1).2.1 rfl
          have hS : posPlantDFA.step 0 0 = 1 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨?_, ?_, ⟨fun h ↦ absurd h h1.2.2.1, fun h ↦ by cases h⟩, ?_⟩
          · simp [h1.1]
          · simp [h1.2.1]
          · refine ⟨fun h ↦ absurd h h1.2.2.2, fun ⟨_, hall⟩ ↦ ?_⟩
            exact absurd (hall 0 (by simp)) (by decide)
        · have h3 := (ih 3).2.2.2.1 rfl
          have hS : posPlantDFA.step 0 1 = 3 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine ⟨fun h ↦ absurd h h3.1, fun h ↦ by cases h⟩
          · refine ⟨fun h ↦ absurd h h3.2.1, fun ⟨_, hall⟩ ↦ ?_⟩
            exact absurd (hall 1 (by simp)) (by decide)
          · simp [h3.2.2.1]
          · simp [h3.2.2.2]
      · subst hs
        rcases haCases with rfl | rfl
        · have h2 := (ih 2).2.2.1 rfl
          have hS : posPlantDFA.step 1 0 = 2 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨?_, ?_, h2.2.2.1, h2.2.2.2⟩
          · simp [h2.1]
          · simp [h2.2.1]
        · have h5 := (ih 5).2.2.2.2.2 rfl
          have hS : posPlantDFA.step 1 1 = 5 := rfl
          rw [DFA.evalFrom_cons, hS, h5]
          refine ⟨⟨fun h ↦ absurd h (by decide), fun h ↦ by cases h⟩,
            ⟨fun h ↦ absurd h (by decide), fun ⟨_, hall⟩ ↦ absurd (hall 1 (by simp)) (by decide)⟩,
            by decide, by decide⟩
      · subst hs
        rcases haCases with rfl | rfl
        · have h2 := (ih 2).2.2.1 rfl
          have hS : posPlantDFA.step 2 0 = 2 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨h2.1, ?_, h2.2.2.1, h2.2.2.2⟩
          simp [h2.2.1]
        · have h5 := (ih 5).2.2.2.2.2 rfl
          have hS : posPlantDFA.step 2 1 = 5 := rfl
          rw [DFA.evalFrom_cons, hS, h5]
          refine ⟨by decide,
            ⟨fun h ↦ absurd h (by decide), fun hall ↦ absurd (hall 1 (by simp)) (by decide)⟩,
            by decide, by decide⟩
      · subst hs
        rcases haCases with rfl | rfl
        · have h5 := (ih 5).2.2.2.2.2 rfl
          have hS : posPlantDFA.step 3 0 = 5 := rfl
          rw [DFA.evalFrom_cons, hS, h5]
          refine ⟨by decide, by decide,
            ⟨fun h ↦ absurd h (by decide), fun h ↦ by cases h⟩,
            ⟨fun h ↦ absurd h (by decide), fun ⟨_, hall⟩ ↦ absurd (hall 0 (by simp)) (by decide)⟩⟩
        · have h4 := (ih 4).2.2.2.2.1 rfl
          have hS : posPlantDFA.step 3 1 = 4 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨h4.1, h4.2.1, ?_, ?_⟩
          · simp [h4.2.2.1]
          · simp [h4.2.2.2]
      · subst hs
        rcases haCases with rfl | rfl
        · have h5 := (ih 5).2.2.2.2.2 rfl
          have hS : posPlantDFA.step 4 0 = 5 := rfl
          rw [DFA.evalFrom_cons, hS, h5]
          refine ⟨by decide, by decide, by decide,
            ⟨fun h ↦ absurd h (by decide), fun hall ↦ absurd (hall 0 (by simp)) (by decide)⟩⟩
        · have h4 := (ih 4).2.2.2.2.1 rfl
          have hS : posPlantDFA.step 4 1 = 4 := rfl
          rw [DFA.evalFrom_cons, hS]
          refine ⟨h4.1, h4.2.1, h4.2.2.1, ?_⟩
          simp [h4.2.2.2]
      · subst hs
        rcases haCases with rfl | rfl
        · exact (ih 5).2.2.2.2.2 rfl
        · exact (ih 5).2.2.2.2.2 rfl
  exact (hFrom w 0).1 rfl

private theorem proj_length_all_eq {S : Set (Fin 2)} {a : Fin 2} (ha : a ∈ S) {w : List (Fin 2)}
    (hw : ∀ x ∈ w, x = a) : (proj S w).length = w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    have hba : b = a := hw b (by simp)
    subst hba
    rw [proj_cons_of_mem ha, List.length_cons, List.length_cons,
      ih (fun x hx ↦ hw x (by simp [hx]))]

private theorem proj_nil_of_all_notMem {S : Set (Fin 2)} {w : List (Fin 2)}
    (hw : ∀ x ∈ w, x ∉ S) : proj S w = [] := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [proj_cons_of_notMem (hw b (by simp)), ih (fun x hx ↦ hw x (by simp [hx]))]

/-- Concrete non-degenerate joint-hypothesis non-vacuity witness: on the infinite regular
languages `K = 0^{≥ 2} ∪ 1^{≥ 2} ⊊ L = 0⁺ ∪ 1⁺` with 2 observers `obsPos 0 = {0}` and
`obsPos 1 = {1}`, `K ⊆ L` is strictly proper, neither single agent can tell on all of `L`,
`OCT` holds, `JointlyObservable` holds, and finite-state observers exist. -/
theorem pos_oct_nonvacuity_witness :
    posSpecDFA.accepts ≤ posPlantDFA.accepts ∧
    posSpecDFA.accepts ≠ posPlantDFA.accepts ∧
    OCT obsPos posSpecDFA.accepts posPlantDFA.accepts ∧
    JointlyObservable obsPos posSpecDFA.accepts posPlantDFA.accepts ∧
    (¬ ∀ ρ ∈ posPlantDFA.accepts, CanTell obsPos posSpecDFA.accepts posPlantDFA.accepts 0 ρ) ∧
    (¬ ∀ ρ ∈ posPlantDFA.accepts, CanTell obsPos posSpecDFA.accepts posPlantDFA.accepts 1 ρ) ∧
    (∃ O : (i : Fin 2) → FiniteStateObserver.{0, 0} obsPos i,
      SatisfiesALTOCT obsPos posSpecDFA.accepts posPlantDFA.accepts (fun i ↦ (O i).observe)) := by
  have hEvalEq : ∀ w, posSpecDFA.eval w = posPlantDFA.eval w := fun _ ↦ rfl
  have hMemK : ∀ w, w ∈ posSpecDFA.accepts ↔
      (w.length ≥ 2 ∧ ∀ x ∈ w, x = 0) ∨ (w.length ≥ 2 ∧ ∀ x ∈ w, x = 1) := by
    intro w
    rw [DFA.mem_accepts, hEvalEq]
    have hE := posPlantDFA_eval_eq w
    change posPlantDFA.eval w ∈ ({2, 4} : Set (Fin 6)) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hE.2.1, hE.2.2.2]
  have hMemL : ∀ w, w ∈ posPlantDFA.accepts ↔
      w = [0] ∨ (w.length ≥ 2 ∧ ∀ x ∈ w, x = 0) ∨
      w = [1] ∨ (w.length ≥ 2 ∧ ∀ x ∈ w, x = 1) := by
    intro w
    rw [DFA.mem_accepts]
    have hE := posPlantDFA_eval_eq w
    change posPlantDFA.eval w ∈ ({1, 2, 3, 4} : Set (Fin 6)) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2]
  have hKL : posSpecDFA.accepts ≤ posPlantDFA.accepts := by
    intro w hw
    rcases (hMemK w).mp hw with h0 | h1
    · exact (hMemL w).mpr (Or.inr (Or.inl h0))
    · exact (hMemL w).mpr (Or.inr (Or.inr (Or.inr h1)))
  have h0MemL : [0] ∈ posPlantDFA.accepts := (hMemL [0]).mpr (Or.inl rfl)
  have h0NotK : [0] ∉ posSpecDFA.accepts := by
    rw [hMemK]; simp
  have h1MemL : [1] ∈ posPlantDFA.accepts := (hMemL [1]).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h1NotK : [1] ∉ posSpecDFA.accepts := by
    rw [hMemK]; simp
  have h00MemK : [0, 0] ∈ posSpecDFA.accepts := (hMemK [0, 0]).mpr (Or.inl ⟨by simp, by simp⟩)
  have h11MemK : [1, 1] ∈ posSpecDFA.accepts := (hMemK [1, 1]).mpr (Or.inr ⟨by simp, by simp⟩)
  have hStrict : posSpecDFA.accepts ≠ posPlantDFA.accepts := fun h ↦ h0NotK (h ▸ h0MemL)
  have h0In0 : (0 : Fin 2) ∈ obsPos 0 := rfl
  have h1Not0 : (1 : Fin 2) ∉ obsPos 0 := by simp [obsPos]
  have h0Not1 : (0 : Fin 2) ∉ obsPos 1 := by simp [obsPos]
  have h1In1 : (1 : Fin 2) ∈ obsPos 1 := rfl
  have hDiff : ∀ w, w ∈ posPlantDFA.accepts \ posSpecDFA.accepts ↔ w = [0] ∨ w = [1] := by
    intro w
    constructor
    · rintro ⟨hwL, hwNotK⟩
      rcases (hMemL w).mp hwL with rfl | h0 | rfl | h1
      · exact Or.inl rfl
      · exact absurd ((hMemK w).mpr (Or.inl h0)) hwNotK
      · exact Or.inr rfl
      · exact absurd ((hMemK w).mpr (Or.inr h1)) hwNotK
    · rintro (rfl | rfl)
      · exact ⟨h0MemL, h0NotK⟩
      · exact ⟨h1MemL, h1NotK⟩
  have hOCT : OCT obsPos posSpecDFA.accepts posPlantDFA.accepts := by
    rw [oct_iff]
    intro ρ hρL
    rcases (hMemL ρ).mp hρL with rfl | ⟨hLen, hAll0⟩ | rfl | ⟨hLen, hAll1⟩
    · refine ⟨0, (canTell_iff _ _ _ 0 [0]).mpr ⟨fun hK ↦ absurd hK h0NotK, fun _ ↦ ?_⟩⟩
      rintro ⟨ρ', hρ'K, hP⟩
      have hLen0 : (proj (obsPos 0) [0]).length = 1 := by
        rw [proj_singleton_of_mem h0In0]; rfl
      rcases (hMemK ρ').mp hρ'K with ⟨hL', hA'⟩ | ⟨_, hA'⟩
      · have hLen' := proj_length_all_eq h0In0 hA'
        have hEq := congrArg List.length hP
        omega
      · have hNil : proj (obsPos 0) ρ' = [] :=
          proj_nil_of_all_notMem (fun x hx ↦ (hA' x hx).symm ▸ h1Not0)
        have hEq := congrArg List.length hP
        rw [hNil, hLen0] at hEq
        simp at hEq
    · refine ⟨0, (canTell_iff _ _ _ 0 ρ).mpr ⟨fun _ ↦ ?_, fun hLK ↦
        absurd ((hMemK ρ).mpr (Or.inl ⟨hLen, hAll0⟩)) hLK.2⟩⟩
      rintro ⟨ρ', hρ'LK, hP⟩
      have hLenρ := proj_length_all_eq h0In0 hAll0
      rcases (hDiff ρ').mp hρ'LK with rfl | rfl
      · have hEq := congrArg List.length hP
        rw [proj_singleton_of_mem h0In0, hLenρ] at hEq
        simp only [List.length_singleton] at hEq
        omega
      · have hEq := congrArg List.length hP
        rw [proj_singleton_of_notMem h1Not0, hLenρ] at hEq
        simp only [List.length_nil] at hEq
        omega
    · refine ⟨1, (canTell_iff _ _ _ 1 [1]).mpr ⟨fun hK ↦ absurd hK h1NotK, fun _ ↦ ?_⟩⟩
      rintro ⟨ρ', hρ'K, hP⟩
      have hLen1 : (proj (obsPos 1) [1]).length = 1 := by
        rw [proj_singleton_of_mem h1In1]; rfl
      rcases (hMemK ρ').mp hρ'K with ⟨_, hA'⟩ | ⟨hL', hA'⟩
      · have hNil : proj (obsPos 1) ρ' = [] :=
          proj_nil_of_all_notMem (fun x hx ↦ (hA' x hx).symm ▸ h0Not1)
        have hEq := congrArg List.length hP
        rw [hNil, hLen1] at hEq
        simp at hEq
      · have hLen' := proj_length_all_eq h1In1 hA'
        have hEq := congrArg List.length hP
        omega
    · refine ⟨1, (canTell_iff _ _ _ 1 ρ).mpr ⟨fun _ ↦ ?_, fun hLK ↦
        absurd ((hMemK ρ).mpr (Or.inr ⟨hLen, hAll1⟩)) hLK.2⟩⟩
      rintro ⟨ρ', hρ'LK, hP⟩
      have hLenρ := proj_length_all_eq h1In1 hAll1
      rcases (hDiff ρ').mp hρ'LK with rfl | rfl
      · have hEq := congrArg List.length hP
        rw [proj_singleton_of_notMem h0Not1, hLenρ] at hEq
        simp only [List.length_nil] at hEq
        omega
      · have hEq := congrArg List.length hP
        rw [proj_singleton_of_mem h1In1, hLenρ] at hEq
        simp only [List.length_singleton] at hEq
        omega
  have hNotAgent0 : ¬ ∀ ρ ∈ posPlantDFA.accepts,
      CanTell obsPos posSpecDFA.accepts posPlantDFA.accepts 0 ρ := by
    intro h0
    have hCT := (canTell_iff _ _ _ 0 [1]).mp (h0 [1] h1MemL)
    apply hCT.2 ⟨h1MemL, h1NotK⟩
    refine ⟨[1, 1], h11MemK, ?_⟩
    rw [proj_singleton_of_notMem h1Not0, proj_cons_of_notMem h1Not0,
      proj_singleton_of_notMem h1Not0]
  have hNotAgent1 : ¬ ∀ ρ ∈ posPlantDFA.accepts,
      CanTell obsPos posSpecDFA.accepts posPlantDFA.accepts 1 ρ := by
    intro h1
    have hCT := (canTell_iff _ _ _ 1 [0]).mp (h1 [0] h0MemL)
    apply hCT.2 ⟨h0MemL, h0NotK⟩
    refine ⟨[0, 0], h00MemK, ?_⟩
    rw [proj_singleton_of_notMem h0Not1, proj_cons_of_notMem h0Not1,
      proj_singleton_of_notMem h0Not1]
  have hRegK : posSpecDFA.accepts.IsRegular := ⟨Fin 6, inferInstance, posSpecDFA, rfl⟩
  have hRegL : posPlantDFA.accepts.IsRegular := ⟨Fin 6, inferInstance, posPlantDFA, rfl⟩
  obtain ⟨O, _, hObsSat⟩ := exists_finiteStateObservers_of_oct obsPos hRegK hRegL hOCT
  exact ⟨hKL, hStrict, hOCT, oct_implies_jo obsPos _ _ hOCT, hNotAgent0, hNotAgent1, ⟨O, hObsSat⟩⟩

end Papers.arxiv_2108_04523
