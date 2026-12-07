module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.NonSymmetric

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Universe Lifting and Feasible Symmetric 6-Vertex Prism Graphs

Constructs the universe-lifting transport `Instance.ulift` (preserving `Feasible` and
`AchievesRendezvous`), the general class `InvPortGraph6` of proper 3-edge-colored 6-vertex graphs
(involution port labelings with `enterPort v p = p`), the all-marked trapping theorem
`InvPortGraph6.all_marked_never_meet`, and the two parameterized families of connected, symmetric,
feasible 6-vertex triangular prisms `prism1Instance a b hab` and `prism2Instance a b hab` used in
`Refutations.lean` to disprove Lemma 2.2, Theorem 2.1, and Corollary 2.1.

## Main definitions

- `PortGraph.ulift`, `Instance.ulift`: universe lifting for rendezvous graphs and instances.
- `InvPortGraph6`: proper 3-edge-colored 6-vertex port-labeled graph.
- `prism1G`, `prism2G`, `prism1Instance`, `prism2Instance`: the two 6-vertex prism families.
- `swap01`: fixed-point-free involution `0↔1, 2↔3, 4↔5`.

## Main results

- `achievesRendezvous_ulift`, `feasible_ulift`: universe-lifting invariance.
- `InvPortGraph6.symmetric_all`: every pair of vertices in an `InvPortGraph6` is symmetric.
- `InvPortGraph6.all_marked_never_meet`: once all 6 vertices are marked with identical histories
  and distinct positions, rendezvous is impossible at all later rounds.
- `prism1_feasible`, `prism2_feasible`: explicit 3-round and 4-round rendezvous witnesses.
- `swap01_invariant_of_no_c`: `swap01`-mirror invariant on `{a, b}`-only executions of `prism1G`.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Universe lifting of `PortGraph` and `Instance` -/

/-- Lift a `PortGraph V` to `ULift.{u} V`. -/
def PortGraph.ulift.{u, v} {V : Type v} (G : PortGraph V) : PortGraph (ULift.{u} V) where
  graph :=
    { Adj := fun x y ↦ G.graph.Adj x.down y.down
      symm := ⟨fun _ _ h ↦ G.graph.symm.1 _ _ h⟩
      loopless := ⟨fun x h ↦ G.graph.loopless.1 x.down h⟩ }
  deg x := G.deg x.down
  portEquiv x :=
    { toFun := fun y ↦ G.portEquiv x.down ⟨y.1.down, y.2⟩
      invFun := fun p ↦ ⟨ULift.up ((G.portEquiv x.down).symm p).1, ((G.portEquiv x.down).symm p).2⟩
      left_inv := fun ⟨⟨y⟩, hy⟩ ↦ by
        apply Subtype.ext
        exact congrArg ULift.up
          (congrArg Subtype.val ((G.portEquiv x.down).symm_apply_apply ⟨y, hy⟩))
      right_inv := fun p ↦ (G.portEquiv x.down).apply_symm_apply p }

/-- Degree evaluation on `G.ulift`. -/
private theorem PortGraph.ulift_deg.{u, v} {V : Type v} (G : PortGraph V) (x : ULift.{u} V) :
    G.ulift.deg x = G.deg x.down := by
  simp [PortGraph.ulift]

/-- Neighbor evaluation on `G.ulift`. -/
private theorem PortGraph.ulift_neighbor.{u, v} {V : Type v} (G : PortGraph V)
    (x : ULift.{u} V) (p : Fin (G.ulift.deg x)) :
    G.ulift.neighbor x p =
      ULift.up (G.neighbor x.down ⟨p.val, lt_of_lt_of_eq p.isLt (G.ulift_deg x)⟩) := by
  rw [PortGraph.neighbor_eq_symm_val, PortGraph.neighbor_eq_symm_val]
  rfl

/-- Entering-port evaluation on `G.ulift`. -/
private theorem PortGraph.ulift_enterPort_val.{u, v} {V : Type v} (G : PortGraph V)
    (x : ULift.{u} V) (p : Fin (G.ulift.deg x)) :
    (G.ulift.enterPort x p).val =
      (G.enterPort x.down ⟨p.val, lt_of_lt_of_eq p.isLt (G.ulift_deg x)⟩).val := by
  rw [PortGraph.enterPort_eq_portEquiv, PortGraph.enterPort_eq_portEquiv]
  have hnb : (G.ulift.neighbor x p).down =
      G.neighbor x.down ⟨p.val, lt_of_lt_of_eq p.isLt (G.ulift_deg x)⟩ :=
    congrArg ULift.down (G.ulift_neighbor x p)
  have hcongr : ∀ (w₁ w₂ : V) (hw : w₁ = w₂)
      (h1 : x.down ∈ G.graph.neighborSet w₁) (h2 : x.down ∈ G.graph.neighborSet w₂),
      (G.portEquiv w₁ ⟨x.down, h1⟩).val = (G.portEquiv w₂ ⟨x.down, h2⟩).val := by
    rintro w₁ _ rfl h1 h2; rfl
  exact hcongr _ _ hnb _ _

/-- Lift a rendezvous `Instance V` to `Instance (ULift.{u} V)`. -/
def Instance.ulift.{u, v} {V : Type v} (inst : Instance V) : Instance (ULift.{u} V) where
  graph := inst.graph.ulift
  countable :=
    have : Countable V := inst.countable
    Function.Injective.countable (f := ULift.down) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ULift.up h
  connected := by
    have : Nonempty (ULift.{u} V) := ⟨ULift.up inst.baseA⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := inst.connected x.down y.down
    have hlift : ∀ {a b : V}, inst.graph.graph.Walk a b →
        inst.graph.ulift.graph.Reachable (ULift.up a) (ULift.up b) := by
      intro a b walk
      induction walk with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih =>
          have hadj' : inst.graph.ulift.graph.Adj (ULift.up _) (ULift.up _) := hadj
          exact hadj'.reachable.trans ih
    exact hlift w
  baseA := ULift.up inst.baseA
  baseB := ULift.up inst.baseB
  base_ne := fun h ↦ inst.base_ne (congrArg ULift.down h)

/-- Single-agent degree-valid move commutes with `ULift.up`. -/
private theorem execMoveOne_ulift.{u, v} {V : Type v} (G : PortGraph V) (M : Set V)
    (M' : Set (ULift.{u} V)) (hM : ∀ w : ULift.{u} V, w ∈ M' ↔ w.down ∈ M)
    (pos : V) (act : Action) (hval : ∀ p, act = .move p → p < G.deg pos) :
    (execMoveOne G.ulift.{u} M' (ULift.up pos) act).1 = ULift.up (execMoveOne G M pos act).1 ∧
    (execMoveOne G.ulift.{u} M' (ULift.up pos) act).2 = (execMoveOne G M pos act).2 := by
  cases act with
  | stay =>
      have h1 := execMoveOne_stay_obs G.ulift.{u} M' (ULift.up pos)
      have h2 := execMoveOne_stay_obs G M pos
      refine ⟨by simp, Obs.ext (by rw [h1.1, h2.1, G.ulift_deg]) (h1.2.1.trans h2.2.1.symm) ?_⟩
      exact Bool.eq_iff_iff.2 (h1.2.2.trans ((hM (ULift.up pos)).trans h2.2.2.symm))
  | move p =>
      have hp : p < G.deg pos := hval p rfl
      have hp' : p < G.ulift.{u}.deg (ULift.up pos) := by rw [G.ulift_deg]; exact hp
      have h1 := execMoveOne_move G.ulift.{u} M' (ULift.up pos) hp'
      have h2 := execMoveOne_move G M pos hp
      have hpos : (execMoveOne G.ulift.{u} M' (ULift.up pos) (.move p)).1 =
          ULift.up (execMoveOne G M pos (.move p)).1 := by
        rw [h1.1, h2.1]
        exact G.ulift_neighbor (ULift.up pos) ⟨p, hp'⟩
      refine ⟨hpos, Obs.ext ?_ ?_ ?_⟩
      · rw [h1.2.1, h2.2.1, G.ulift_deg, G.ulift_neighbor]
      · rw [h1.2.2.1, h2.2.2.1]
        exact congrArg some (G.ulift_enterPort_val (ULift.up pos) ⟨p, hp'⟩)
      · apply Bool.eq_iff_iff.2
        rw [h1.2.2.2, h2.2.2.2, G.ulift_neighbor]
        exact hM _

/-- Synchronous execution commutes with `Instance.ulift`. -/
private theorem runState_ulift.{u, v} {V : Type v} (inst : Instance V) (alg : Algorithm) (t : ℕ) :
    (inst.ulift.{u}.runState alg t).posA = ULift.up (inst.runState alg t).posA ∧
    (inst.ulift.{u}.runState alg t).posB = ULift.up (inst.runState alg t).posB ∧
    (inst.ulift.{u}.runState alg t).histA = (inst.runState alg t).histA ∧
    (inst.ulift.{u}.runState alg t).histB = (inst.runState alg t).histB ∧
    ∀ w : ULift.{u} V, w ∈ (inst.ulift.{u}.runState alg t).marked ↔
      w.down ∈ (inst.runState alg t).marked := by
  induction t with
  | zero =>
      simp only [Instance.runState_zero, execInit_posA, execInit_posB, execInit_histA,
        execInit_histB, execInit_marked]
      refine ⟨rfl, rfl, rfl, rfl, fun ⟨w⟩ ↦ ?_⟩
      simp [Instance.ulift]
  | succ t ih =>
      rcases ih with ⟨hpA, hpB, hhA, hhB, hM⟩
      have hA := execMoveOne_ulift inst.graph _ _ hM (inst.runState alg t).posA
        (alg.step (inst.runState alg t).histA) (fun _ hp ↦ inst.step_valid_A alg t hp)
      have hB := execMoveOne_ulift inst.graph _ _ hM (inst.runState alg t).posB
        (alg.step (inst.runState alg t).histB) (fun _ hp ↦ inst.step_valid_B alg t hp)
      simp only [Instance.runState_succ, execStep_posA, execStep_posB, execStep_histA,
        execStep_histB, execStep_marked]
      have hG : inst.ulift.{u}.graph = inst.graph.ulift.{u} := rfl
      rw [hG, hpA, hpB, hhA, hhB]
      refine ⟨hA.1, hB.1, by rw [hA.2], by rw [hB.2], fun ⟨w⟩ ↦ ?_⟩
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hA.1, hB.1, hM]
      constructor
      · rintro (hw | hw | hw)
        · exact Or.inl hw
        · exact Or.inr (Or.inl (congrArg ULift.down hw))
        · exact Or.inr (Or.inr (congrArg ULift.down hw))
      · rintro (hw | rfl | rfl)
        · exact Or.inl hw
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

/-- `AchievesRendezvous` is preserved by `Instance.ulift`. -/
theorem achievesRendezvous_ulift.{u, v} {V : Type v} (inst : Instance V) (alg : Algorithm) :
    inst.ulift.{u}.AchievesRendezvous alg ↔ inst.AchievesRendezvous alg := by
  simp only [Instance.achievesRendezvous_iff]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · have h := runState_ulift.{u} inst alg t
    rw [h.1, h.2.1] at ht
    exact congrArg ULift.down ht
  · have h := runState_ulift.{u} inst alg t
    rw [h.1, h.2.1, ht]

/-- `Feasible` is preserved by `Instance.ulift`. -/
theorem feasible_ulift.{u, v} {V : Type v} (inst : Instance V) :
    inst.ulift.{u}.Feasible ↔ inst.Feasible := by
  simp only [Instance.feasible_iff, achievesRendezvous_ulift.{u}]

/-! ### Proper 3-edge-colored 6-vertex graphs (`InvPortGraph6`) -/

/-- A proper 3-edge-colored 6-vertex graph specified by three fixed-point-free disjoint involutions
on `Fin 6`, giving a 3-regular `PortGraph (Fin 6)` in which every port `p` enters at port `p`. -/
structure InvPortGraph6 where
  /-- Neighbor function for each port `p : Fin 3` and vertex `v : Fin 6`. -/
  nbr : Fin 3 → Fin 6 → Fin 6
  /-- Every port is an involution (`nbr p (nbr p v) = v`). -/
  invol : ∀ p v, nbr p (nbr p v) = v
  /-- Every port is loopless (`nbr p v ≠ v`). -/
  no_fix : ∀ p v, nbr p v ≠ v
  /-- Distinct ports at a vertex lead to distinct neighbors. -/
  disj : ∀ p q v, p ≠ q → nbr p v ≠ nbr q v

namespace InvPortGraph6

/-- Underlying simple graph of an `InvPortGraph6`. -/
def toSimpleGraph (G : InvPortGraph6) : SimpleGraph (Fin 6) where
  Adj u v := ∃ p : Fin 3, G.nbr p u = v
  symm := ⟨fun _ _ ⟨p, hp⟩ ↦ ⟨p, by rw [← hp, G.invol]⟩⟩
  loopless := ⟨fun v ⟨p, hp⟩ ↦ G.no_fix p v hp⟩

/-- `PortGraph (Fin 6)` induced by `G : InvPortGraph6` (`deg = 3`, `neighbor v p = G.nbr p v`,
`enterPort v p = p`). -/
def toPortGraph (G : InvPortGraph6) : PortGraph (Fin 6) where
  graph := G.toSimpleGraph
  deg _ := 3
  portEquiv v :=
    { toFun := fun w ↦
        if G.nbr 0 v = w.1 then 0
        else if G.nbr 1 v = w.1 then 1
        else 2
      invFun := fun p ↦ ⟨G.nbr p v, ⟨p, rfl⟩⟩
      left_inv := by
        rintro ⟨w, ⟨p, hp⟩⟩
        apply Subtype.ext
        subst hp
        fin_cases p
        · simp
        · have hne : G.nbr 0 v ≠ G.nbr 1 v := G.disj 0 1 v (by decide)
          simp [hne]
        · have h0 : G.nbr 0 v ≠ G.nbr 2 v := G.disj 0 2 v (by decide)
          have h1 : G.nbr 1 v ≠ G.nbr 2 v := G.disj 1 2 v (by decide)
          simp [h0, h1]
      right_inv := by
        intro p
        fin_cases p
        · simp
        · have hne : G.nbr 0 v ≠ G.nbr 1 v := G.disj 0 1 v (by decide)
          simp [hne]
        · have h0 : G.nbr 0 v ≠ G.nbr 2 v := G.disj 0 2 v (by decide)
          have h1 : G.nbr 1 v ≠ G.nbr 2 v := G.disj 1 2 v (by decide)
          simp [h0, h1] }

/-- Every vertex of `G.toPortGraph` has degree `3`. -/
theorem deg_eq (G : InvPortGraph6) (v : Fin 6) : G.toPortGraph.deg v = 3 := by
  simp [toPortGraph]

/-- Moving along port `p` in `G.toPortGraph` reaches `G.nbr ⟨p.val, _⟩ v`. -/
theorem neighbor_eq (G : InvPortGraph6) (v : Fin 6) (p : Fin (G.toPortGraph.deg v)) :
    G.toPortGraph.neighbor v p =
      G.nbr ⟨p.val, lt_of_lt_of_eq p.isLt (G.deg_eq v)⟩ v := by
  rw [PortGraph.neighbor_eq_symm_val]
  rfl

/-- Every port `p` in `G.toPortGraph` enters the neighbor via the same port number `p.val`. -/
theorem enterPort_val (G : InvPortGraph6) (v : Fin 6) (p : Fin (G.toPortGraph.deg v)) :
    (G.toPortGraph.enterPort v p).val = p.val := by
  let p3 : Fin 3 := ⟨p.val, lt_of_lt_of_eq p.isLt (G.deg_eq v)⟩
  rw [PortGraph.enterPort_eq_portEquiv]
  have hnb : G.toPortGraph.neighbor v p = G.nbr p3 v := G.neighbor_eq v p
  have heq : ∀ (q : Fin 3) (w : Fin 6) (hw : w = G.nbr q v)
      (hmem : v ∈ G.toPortGraph.graph.neighborSet w),
      (G.toPortGraph.portEquiv w ⟨v, hmem⟩).val = q.val := by
    rintro q w rfl hmem
    change (if G.nbr 0 (G.nbr q v) = v then (0 : Fin 3)
      else if G.nbr 1 (G.nbr q v) = v then 1 else 2).val = q.val
    fin_cases q
    · simp [G.invol]
    · have hne : G.nbr 0 (G.nbr 1 v) ≠ v := by
        intro h
        have h1 := congrArg (G.nbr 0) h
        rw [G.invol] at h1
        exact G.disj 0 1 v (by decide) h1.symm
      simp [G.invol, hne]
    · have h0 : G.nbr 0 (G.nbr 2 v) ≠ v := by
        intro h
        have h1 := congrArg (G.nbr 0) h
        rw [G.invol] at h1
        exact G.disj 0 2 v (by decide) h1.symm
      have h1 : G.nbr 1 (G.nbr 2 v) ≠ v := by
        intro h
        have h2 := congrArg (G.nbr 1) h
        rw [G.invol] at h2
        exact G.disj 1 2 v (by decide) h2.symm
      simp [h0, h1]
  exact heq p3 _ hnb _

/-- Valid paths in `G.toPortGraph` depend only on the port pairs `(p, p)` with `p < 3`, not on the
starting vertex. -/
theorem isValidPath_iff (G : InvPortGraph6) (v : Fin 6) (π : PortPath) :
    G.toPortGraph.IsValidPath v π ↔ ∀ pq ∈ π, pq.1 < 3 ∧ pq.2 = pq.1 := by
  induction π generalizing v with
  | nil =>
      simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
      exact (G.toPortGraph.isValidPath_iff_exists v []).2 ⟨v, G.toPortGraph.followPath_nil v⟩
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      rw [PortGraph.isValidPath_iff_exists, PortGraph.followPath_cons]
      simp only [List.mem_cons, forall_eq_or_imp]
      by_cases hp : p < 3
      · have hp' : p < G.toPortGraph.deg v := by rw [G.deg_eq]; exact hp
        have hep : (G.toPortGraph.enterPort v ⟨p, hp'⟩).val = p := G.enterPort_val v ⟨p, hp'⟩
        simp only [hp', ↓reduceDIte, hep]
        by_cases hqp : p = q
        · subst hqp
          simp only [↓reduceIte, hp, and_self, true_and]
          rw [← PortGraph.isValidPath_iff_exists]
          exact ih _
        · have hnq : q ≠ p := Ne.symm hqp
          simp [hqp, hnq]
      · have hp' : ¬ (p < G.toPortGraph.deg v) := by rw [G.deg_eq]; exact hp
        simp [hp, hp']

/-- Every pair of vertices in `G.toPortGraph` is symmetric. -/
theorem symmetric_all (G : InvPortGraph6) (u v : Fin 6) : G.toPortGraph.Symmetric u v := by
  rw [PortGraph.symmetric_iff]
  intro π
  rw [G.isValidPath_iff u π, G.isValidPath_iff v π]

/-- Every port involution `G.nbr p` is injective. -/
theorem nbr_injective (G : InvPortGraph6) (p : Fin 3) : Function.Injective (G.nbr p) := by
  intro u v h
  have := congrArg (G.nbr p) h
  simpa [G.invol] using this

/-- **All-marked trapping lemma**: in any `InvPortGraph6`, if at round `t₀` all 6 vertices are
marked, both agents have identical histories, and they occupy distinct vertices, then they remain
with identical histories and distinct positions for all `t ≥ t₀`. -/
theorem all_marked_never_meet (G : InvPortGraph6) (inst : Instance (Fin 6))
    (hG : inst.graph = G.toPortGraph) (alg : Algorithm) (t₀ : ℕ)
    (hhist : (inst.runState alg t₀).histA = (inst.runState alg t₀).histB)
    (hpos : (inst.runState alg t₀).posA ≠ (inst.runState alg t₀).posB)
    (hmark : (inst.runState alg t₀).marked = Set.univ) :
    ∀ k : ℕ,
      (inst.runState alg (t₀ + k)).histA = (inst.runState alg (t₀ + k)).histB ∧
      (inst.runState alg (t₀ + k)).posA ≠ (inst.runState alg (t₀ + k)).posB ∧
      (inst.runState alg (t₀ + k)).marked = Set.univ := by
  rcases inst with ⟨g, hcnt, hconn, bA, bB, hne⟩
  dsimp only at hG
  subst hG
  let inst : Instance (Fin 6) := ⟨G.toPortGraph, hcnt, hconn, bA, bB, hne⟩
  change ∀ k : ℕ,
    (inst.runState alg (t₀ + k)).histA = (inst.runState alg (t₀ + k)).histB ∧
    (inst.runState alg (t₀ + k)).posA ≠ (inst.runState alg (t₀ + k)).posB ∧
    (inst.runState alg (t₀ + k)).marked = Set.univ
  intro k
  induction k with
  | zero => exact ⟨hhist, hpos, hmark⟩
  | succ k ih =>
      rcases ih with ⟨hh, hp, hm⟩
      have hactEq : alg.step (inst.runState alg (t₀ + k)).histB =
          alg.step (inst.runState alg (t₀ + k)).histA := by rw [hh]
      rw [Nat.add_succ]
      simp only [Instance.runState_succ, execStep_histA, execStep_histB, execStep_posA,
        execStep_posB, execStep_marked, hm, hactEq, Set.univ_union]
      cases hact : alg.step (inst.runState alg (t₀ + k)).histA with
      | stay =>
          have hA := execMoveOne_stay_obs G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posA
          have hB := execMoveOne_stay_obs G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posB
          have hobs :
              (execMoveOne G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posA .stay).2 =
              (execMoveOne G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posB .stay).2 := by
            apply Obs.ext
            · rw [hA.1, hB.1, G.deg_eq, G.deg_eq]
            · rw [hA.2.1, hB.2.1]
            · apply Bool.eq_iff_iff.2
              rw [hA.2.2, hB.2.2]
              simp
          exact ⟨by rw [hh, hobs], by simpa using hp, trivial⟩
      | move p =>
          have hpA : p < G.toPortGraph.deg (inst.runState alg (t₀ + k)).posA :=
            inst.step_valid_A alg (t₀ + k) hact
          have hp3 : p < 3 := by rwa [G.deg_eq] at hpA
          have hpB : p < G.toPortGraph.deg (inst.runState alg (t₀ + k)).posB := by
            rw [G.deg_eq]; exact hp3
          have hA := execMoveOne_move G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posA hpA
          have hB := execMoveOne_move G.toPortGraph Set.univ (inst.runState alg (t₀ + k)).posB hpB
          have hobs :
              (execMoveOne G.toPortGraph Set.univ
                (inst.runState alg (t₀ + k)).posA (.move p)).2 =
              (execMoveOne G.toPortGraph Set.univ
                (inst.runState alg (t₀ + k)).posB (.move p)).2 := by
            apply Obs.ext
            · rw [hA.2.1, hB.2.1, G.deg_eq, G.deg_eq]
            · rw [hA.2.2.1, hB.2.2.1, G.enterPort_val, G.enterPort_val]
            · apply Bool.eq_iff_iff.2
              rw [hA.2.2.2, hB.2.2.2]
              simp
          refine ⟨by rw [hh, hobs], ?_, trivial⟩
          rw [hA.1, hB.1, G.neighbor_eq, G.neighbor_eq]
          intro heq
          exact hp (G.nbr_injective ⟨p, hp3⟩ heq)

end InvPortGraph6

/-! ### Two feasible symmetric 6-vertex prism families (`prism1Instance`, `prism2Instance`) -/

/-- The unique third port in `Fin 3` distinct from `a` and `b`. -/
@[expose] def thirdPort (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 then 1
  else 2

/-- Properties of `thirdPort a b` when `a ≠ b`. -/
theorem thirdPort_spec {a b : Fin 3} (hab : a ≠ b) :
    thirdPort a b ≠ a ∧ thirdPort a b ≠ b ∧
    ∀ p : Fin 3, p = a ∨ p = b ∨ p = thirdPort a b := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | exact ⟨by decide, by decide, fun p ↦ by fin_cases p <;> decide⟩

/-- Involution `A` shared by both prism families: `0↔2, 1↔3, 4↔5`. -/
@[expose] def invA : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 5
  | 5 => 4

/-- Involution `B₁` of the first prism family: `0↔4, 1↔5, 2↔3`. -/
@[expose] def invB1 : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 5
  | 2 => 3
  | 3 => 2
  | 4 => 0
  | 5 => 1

/-- Involution `C₁` of the first prism family: `0↔5, 1↔2, 3↔4`. -/
@[expose] def invC1 : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | 5 => 0

/-- Involution `B₂` of the second prism family: `0↔1, 2↔4, 3↔5`. -/
@[expose] def invB2 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3

/-- Involution `C₂` of the second prism family: `0↔3, 1↔4, 2↔5`. -/
@[expose] def invC2 : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2

/-- Fixed-point-free involution `swap01 : 0↔1, 2↔3, 4↔5`, a port-preserving automorphism of the
`(invA, invB1)` subgraph. -/
@[expose] def swap01 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

/-- `swap01` is a fixed-point-free involution commuting with `invA` and `invB1`. -/
theorem swap01_props :
    (∀ v : Fin 6, swap01 (swap01 v) = v) ∧
    (∀ v : Fin 6, swap01 v ≠ v) ∧
    (∀ v : Fin 6, swap01 (invA v) = invA (swap01 v)) ∧
    (∀ v : Fin 6, swap01 (invB1 v) = invB1 (swap01 v)) := by
  refine ⟨fun v ↦ by fin_cases v <;> rfl, fun v ↦ by fin_cases v <;> decide,
    fun v ↦ by fin_cases v <;> rfl, fun v ↦ by fin_cases v <;> rfl⟩

/-- Concrete point evaluations of `invA`, `invB1`, `invC1`, `invB2`, and `swap01` on `Fin 6`. -/
theorem prism_inv_vals :
    invA 0 = 2 ∧ invB1 0 = 4 ∧ invB1 1 = 5 ∧ invC1 0 = 5 ∧ invC1 2 = 1 ∧
    invB2 2 = 4 ∧ invB2 3 = 5 ∧ swap01 0 = 1 ∧ swap01 2 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- First 6-vertex triangular prism `prism1G a b` assigning `invA` to port `a`, `invB1` to port `b`,
and `invC1` to `thirdPort a b`. -/
def prism1G (a b : Fin 3) (hab : a ≠ b) : InvPortGraph6 where
  nbr p := if p = a then invA else if p = b then invB1 else invC1
  invol p v := by
    split_ifs <;> fin_cases v <;> rfl
  no_fix p v := by
    split_ifs <;> fin_cases v <;> decide
  disj p q v hpq := by
    have hts := thirdPort_spec hab
    rcases hts.2.2 p with rfl | rfl | rfl <;> rcases hts.2.2 q with rfl | rfl | rfl
    · exact absurd rfl hpq
    · simp only [↓reduceIte, hab.symm]; fin_cases v <;> decide
    · simp only [↓reduceIte, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hab.symm]; fin_cases v <;> decide
    · exact absurd rfl hpq
    · simp only [↓reduceIte, hab.symm, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hab.symm, hts.1, hts.2.1]; fin_cases v <;> decide
    · exact absurd rfl hpq

/-- Second 6-vertex triangular prism `prism2G a b` assigning `invA` to port `a`, `invB2` to port
`b`, and `invC2` to `thirdPort a b`. -/
def prism2G (a b : Fin 3) (hab : a ≠ b) : InvPortGraph6 where
  nbr p := if p = a then invA else if p = b then invB2 else invC2
  invol p v := by
    split_ifs <;> fin_cases v <;> rfl
  no_fix p v := by
    split_ifs <;> fin_cases v <;> decide
  disj p q v hpq := by
    have hts := thirdPort_spec hab
    rcases hts.2.2 p with rfl | rfl | rfl <;> rcases hts.2.2 q with rfl | rfl | rfl
    · exact absurd rfl hpq
    · simp only [↓reduceIte, hab.symm]; fin_cases v <;> decide
    · simp only [↓reduceIte, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hab.symm]; fin_cases v <;> decide
    · exact absurd rfl hpq
    · simp only [↓reduceIte, hab.symm, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hts.1, hts.2.1]; fin_cases v <;> decide
    · simp only [↓reduceIte, hab.symm, hts.1, hts.2.1]; fin_cases v <;> decide
    · exact absurd rfl hpq

/-- Neighbor-function evaluations for `prism1G`. -/
theorem prism1G_nbr (a b : Fin 3) (hab : a ≠ b) (v : Fin 6) :
    (prism1G a b hab).nbr a v = invA v ∧
    (prism1G a b hab).nbr b v = invB1 v ∧
    (prism1G a b hab).nbr (thirdPort a b) v = invC1 v := by
  have hts := thirdPort_spec hab
  exact ⟨by simp [prism1G], by simp [prism1G, hab.symm], by simp [prism1G, hts.1, hts.2.1]⟩

/-- Neighbor-function evaluations for `prism2G`. -/
theorem prism2G_nbr (a b : Fin 3) (hab : a ≠ b) (v : Fin 6) :
    (prism2G a b hab).nbr a v = invA v ∧
    (prism2G a b hab).nbr b v = invB2 v ∧
    (prism2G a b hab).nbr (thirdPort a b) v = invC2 v := by
  have hts := thirdPort_spec hab
  exact ⟨by simp [prism2G], by simp [prism2G, hab.symm], by simp [prism2G, hts.1, hts.2.1]⟩

/-- First prism rendezvous instance on `Fin 6` with symmetric bases `baseA = 0`, `baseB = 1`. -/
def prism1Instance (a b : Fin 3) (hab : a ≠ b) : Instance (Fin 6) where
  graph := (prism1G a b hab).toPortGraph
  countable := inferInstance
  connected := by
    refine ⟨fun u v ↦ ?_⟩
    let c := thirdPort a b
    have hts := thirdPort_spec hab
    have h0 : ∀ w : Fin 6, (prism1G a b hab).toSimpleGraph.Reachable 0 w := fun w ↦ by
      have ha0 : (prism1G a b hab).toSimpleGraph.Adj 0 2 := ⟨a, by simp [prism1G, invA]⟩
      have hb0 : (prism1G a b hab).toSimpleGraph.Adj 0 4 :=
        ⟨b, by simp [prism1G, hab.symm, invB1]⟩
      have hc0 : (prism1G a b hab).toSimpleGraph.Adj 0 5 :=
        ⟨c, by simp [prism1G, c, hts.1, hts.2.1, invC1]⟩
      have hb2 : (prism1G a b hab).toSimpleGraph.Adj 2 3 :=
        ⟨b, by simp [prism1G, hab.symm, invB1]⟩
      have hc2 : (prism1G a b hab).toSimpleGraph.Adj 2 1 :=
        ⟨c, by simp [prism1G, c, hts.1, hts.2.1, invC1]⟩
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable ha0).trans (SimpleGraph.Adj.reachable hc2)
      · exact SimpleGraph.Adj.reachable ha0
      · exact (SimpleGraph.Adj.reachable ha0).trans (SimpleGraph.Adj.reachable hb2)
      · exact SimpleGraph.Adj.reachable hb0
      · exact SimpleGraph.Adj.reachable hc0
    exact (h0 u).symm.trans (h0 v)
  baseA := 0
  baseB := 1
  base_ne := by decide

/-- Second prism rendezvous instance on `Fin 6` with symmetric bases `baseA = 0`, `baseB = 1`. -/
def prism2Instance (a b : Fin 3) (hab : a ≠ b) : Instance (Fin 6) where
  graph := (prism2G a b hab).toPortGraph
  countable := inferInstance
  connected := by
    refine ⟨fun u v ↦ ?_⟩
    let c := thirdPort a b
    have hts := thirdPort_spec hab
    have h0 : ∀ w : Fin 6, (prism2G a b hab).toSimpleGraph.Reachable 0 w := fun w ↦ by
      have ha0 : (prism2G a b hab).toSimpleGraph.Adj 0 2 := ⟨a, by simp [prism2G, invA]⟩
      have hb0 : (prism2G a b hab).toSimpleGraph.Adj 0 1 :=
        ⟨b, by simp [prism2G, hab.symm, invB2]⟩
      have hc0 : (prism2G a b hab).toSimpleGraph.Adj 0 3 :=
        ⟨c, by simp [prism2G, c, hts.1, hts.2.1, invC2]⟩
      have hb2 : (prism2G a b hab).toSimpleGraph.Adj 2 4 :=
        ⟨b, by simp [prism2G, hab.symm, invB2]⟩
      have hc2 : (prism2G a b hab).toSimpleGraph.Adj 2 5 :=
        ⟨c, by simp [prism2G, c, hts.1, hts.2.1, invC2]⟩
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable hb0
      · exact SimpleGraph.Adj.reachable ha0
      · exact SimpleGraph.Adj.reachable hc0
      · exact (SimpleGraph.Adj.reachable ha0).trans (SimpleGraph.Adj.reachable hb2)
      · exact (SimpleGraph.Adj.reachable ha0).trans (SimpleGraph.Adj.reachable hc2)
    exact (h0 u).symm.trans (h0 v)
  baseA := 0
  baseB := 1
  base_ne := by decide

/-- Field projections of `prism1Instance`. -/
theorem prism1Instance_fields (a b : Fin 3) (hab : a ≠ b) :
    (prism1Instance a b hab).graph = (prism1G a b hab).toPortGraph ∧
    (prism1Instance a b hab).baseA = 0 ∧
    (prism1Instance a b hab).baseB = 1 :=
  ⟨by simp [prism1Instance], by simp [prism1Instance], by simp [prism1Instance]⟩

/-- Field projections of `prism2Instance`. -/
theorem prism2Instance_fields (a b : Fin 3) (hab : a ≠ b) :
    (prism2Instance a b hab).graph = (prism2G a b hab).toPortGraph ∧
    (prism2Instance a b hab).baseA = 0 ∧
    (prism2Instance a b hab).baseB = 1 :=
  ⟨by simp [prism2Instance], by simp [prism2Instance], by simp [prism2Instance]⟩

/-- Helper: guarded move valid for any observation history `h`. -/
private def safeHistMove (h : List Obs) (p : ℕ) : Action :=
  match h.getLast? with
  | some o => if p < o.degree then .move p else .stay
  | none => .stay

/-- Degree validity of `safeHistMove`. -/
private theorem safeHistMove_valid (h : List Obs) (o : Obs) (hlast : h.getLast? = some o)
    (p q : ℕ) (hq : safeHistMove h p = .move q) : q < o.degree := by
  unfold safeHistMove at hq
  rw [hlast] at hq
  dsimp only at hq
  split_ifs at hq with hp
  cases hq
  exact hp

/-- Explicit 3-round rendezvous witness algorithm for `prism1Instance a b hab`. -/
private def witnessAlg1 (a b : Fin 3) : Algorithm where
  step h :=
    match h with
    | [_] => safeHistMove h (thirdPort a b).val
    | [_, _] => safeHistMove h b.val
    | [_, _, o₂] => if o₂.wasMarked then .stay else safeHistMove h a.val
    | _ => .stay
  step_valid h o hlast p hp := by
    cases h with
    | nil => simp at hlast
    | cons o₀ r1 =>
        cases r1 with
        | nil => exact safeHistMove_valid _ o hlast _ p hp
        | cons o₁ r2 =>
            cases r2 with
            | nil => exact safeHistMove_valid _ o hlast _ p hp
            | cons o₂ r3 =>
                cases r3 with
                | nil =>
                    dsimp only at hp
                    split_ifs at hp
                    exact safeHistMove_valid _ o hlast _ p hp
                | cons _ _ => cases hp

/-- Explicit 4-round rendezvous witness algorithm for `prism2Instance a b hab`. -/
private def witnessAlg2 (a b : Fin 3) : Algorithm where
  step h :=
    match h with
    | [_] => safeHistMove h (thirdPort a b).val
    | [_, _] => safeHistMove h a.val
    | [_, _, o₂] => if o₂.wasMarked then .stay else safeHistMove h b.val
    | [_, _, o₂, _] => if o₂.wasMarked then .stay else safeHistMove h a.val
    | _ => .stay
  step_valid h o hlast p hp := by
    cases h with
    | nil => simp at hlast
    | cons o₀ r1 =>
        cases r1 with
        | nil => exact safeHistMove_valid _ o hlast _ p hp
        | cons o₁ r2 =>
            cases r2 with
            | nil => exact safeHistMove_valid _ o hlast _ p hp
            | cons o₂ r3 =>
                cases r3 with
                | nil =>
                    dsimp only at hp
                    split_ifs at hp
                    exact safeHistMove_valid _ o hlast _ p hp
                | cons o₃ r4 =>
                    cases r4 with
                    | nil =>
                        dsimp only at hp
                        split_ifs at hp
                        exact safeHistMove_valid _ o hlast _ p hp
                    | cons _ _ => cases hp

/-- Every instance in the first prism family `prism1Instance a b hab` is feasible (met in 3 rounds).
-/
theorem prism1_feasible (a b : Fin 3) (hab : a ≠ b) : (prism1Instance a b hab).Feasible := by
  rw [Instance.feasible_iff]
  let inst := prism1Instance a b hab
  let G := prism1G a b hab
  let c := thirdPort a b
  have hfl := prism1Instance_fields a b hab
  have hG : inst.graph = G.toPortGraph := hfl.1
  have hbA : inst.baseA = 0 := hfl.2.1
  have hbB : inst.baseB = 1 := hfl.2.2
  have hnbA : ∀ v (h : a.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨a.val, h⟩ = invA v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism1G_nbr a b hab v).1
  have hnbB : ∀ v (h : b.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨b.val, h⟩ = invB1 v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism1G_nbr a b hab v).2.1
  have hnbC : ∀ v (h : c.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨c.val, h⟩ = invC1 v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism1G_nbr a b hab v).2.2
  have haDeg : ∀ v, a.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact a.isLt
  have hbDeg : ∀ v, b.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact b.isLt
  have hcDeg : ∀ v, c.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact c.isLt
  refine ⟨witnessAlg1 a b, (Instance.achievesRendezvous_iff inst (witnessAlg1 a b)).2 ⟨3, ?_⟩⟩
  -- Round 0 → 1: both take port `c` (`0 → 5`, `1 → 2`)
  have hh0A : (inst.runState (witnessAlg1 a b) 0).histA = [⟨3, none, false⟩] := by
    rw [Instance.runState_zero, execInit_histA, hG, G.deg_eq]
  have hh0B : (inst.runState (witnessAlg1 a b) 0).histB = [⟨3, none, false⟩] := by
    rw [Instance.runState_zero, execInit_histB, hG, G.deg_eq]
  have hp0A : (inst.runState (witnessAlg1 a b) 0).posA = 0 := by
    rw [Instance.runState_zero, execInit_posA, hbA]
  have hp0B : (inst.runState (witnessAlg1 a b) 0).posB = 1 := by
    rw [Instance.runState_zero, execInit_posB, hbB]
  have hm0 : (inst.runState (witnessAlg1 a b) 0).marked = ({0, 1} : Set (Fin 6)) := by
    rw [Instance.runState_zero, execInit_marked, hbA, hbB]
  have hact0A : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 0).histA = .move c.val := by
    rw [hh0A]; simp [witnessAlg1, safeHistMove, c]
  have hact0B : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 0).histB = .move c.val := by
    rw [hh0B]; simp [witnessAlg1, safeHistMove, c]
  have h1A := execMoveOne_move G.toPortGraph ({0, 1} : Set (Fin 6)) 0 (hcDeg 0)
  have h1B := execMoveOne_move G.toPortGraph ({0, 1} : Set (Fin 6)) 1 (hcDeg 1)
  have hpos1A : (inst.runState (witnessAlg1 a b) 1).posA = 5 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_posA, hG, hm0, hp0A, hact0A,
      h1A.1, hnbC]; rfl
  have hpos1B : (inst.runState (witnessAlg1 a b) 1).posB = 2 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_posB, hG, hm0, hp0B, hact0B,
      h1B.1, hnbC]; rfl
  have hmark1 : (inst.runState (witnessAlg1 a b) 1).marked = ({0, 1, 5, 2} : Set (Fin 6)) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_marked, hG, hm0, hp0A, hp0B,
      hact0A, hact0B, h1A.1, h1B.1, hnbC, hnbC]
    ext x; fin_cases x <;> simp [invC1]
  set o₁A := (execMoveOne G.toPortGraph ({0, 1} : Set (Fin 6)) 0 (.move c.val)).2
  set o₁B := (execMoveOne G.toPortGraph ({0, 1} : Set (Fin 6)) 1 (.move c.val)).2
  have hd1A : o₁A.degree = 3 := by rw [h1A.2.1, G.deg_eq]
  have hd1B : o₁B.degree = 3 := by rw [h1B.2.1, G.deg_eq]
  have hh1A : (inst.runState (witnessAlg1 a b) 1).histA = [⟨3, none, false⟩, o₁A] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_histA, hact0A, hh0A, hG,
      hm0, hp0A]; rfl
  have hh1B : (inst.runState (witnessAlg1 a b) 1).histB = [⟨3, none, false⟩, o₁B] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_histB, hact0B, hh0B, hG,
      hm0, hp0B]; rfl
  -- Round 1 → 2: both take port `b` (`5 → 1` marked, `2 → 3` unmarked)
  have hact1A : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 1).histA = .move b.val := by
    rw [hh1A]; simp [witnessAlg1, safeHistMove, hd1A, b.isLt]
  have hact1B : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 1).histB = .move b.val := by
    rw [hh1B]; simp [witnessAlg1, safeHistMove, hd1B, b.isLt]
  have h2A := execMoveOne_move G.toPortGraph ({0, 1, 5, 2} : Set (Fin 6)) 5 (hbDeg 5)
  have h2B := execMoveOne_move G.toPortGraph ({0, 1, 5, 2} : Set (Fin 6)) 2 (hbDeg 2)
  have hpos2A : (inst.runState (witnessAlg1 a b) 2).posA = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_posA, hG, hmark1, hpos1A,
      hact1A, h2A.1, hnbB]; rfl
  have hpos2B : (inst.runState (witnessAlg1 a b) 2).posB = 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_posB, hG, hmark1, hpos1B,
      hact1B, h2B.1, hnbB]; rfl
  have hwm2A :
      (execMoveOne G.toPortGraph ({0, 1, 5, 2} : Set (Fin 6)) 5 (.move b.val)).2.wasMarked =
        true := h2A.2.2.2.2 (by rw [hnbB]; simp [invB1])
  have hwm2B :
      (execMoveOne G.toPortGraph ({0, 1, 5, 2} : Set (Fin 6)) 2 (.move b.val)).2.wasMarked =
        false := by
    by_contra hne
    have hmem := h2B.2.2.2.1 (Bool.eq_true_of_not_eq_false hne)
    rw [hnbB] at hmem
    simp [invB1] at hmem
  -- Round 2 → 3: `A` stays at `1`, `B` takes port `a` (`3 → 1`)
  have hact2A : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 2).histA = .stay := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_histA, hact1A, hh1A, hG,
      hmark1, hpos1A]
    simp [witnessAlg1, hwm2A]
  have hd2B : (execMoveOne G.toPortGraph ({0, 1, 5, 2} : Set (Fin 6)) 2 (.move b.val)).2.degree =
      3 := by rw [h2B.2.1, G.deg_eq]
  have hact2B : (witnessAlg1 a b).step (inst.runState (witnessAlg1 a b) 2).histB = .move a.val := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_histB, hact1B, hh1B, hG,
      hmark1, hpos1B]
    simp [witnessAlg1, hwm2B, safeHistMove, hd2B, a.isLt]
  have h3B := execMoveOne_move G.toPortGraph (inst.runState (witnessAlg1 a b) 2).marked 3 (haDeg 3)
  rw [show (3 : ℕ) = 2 + 1 from rfl, Instance.runState_succ, execStep_posA, execStep_posB, hact2A,
    hact2B, hpos2A, hpos2B, hG, execMoveOne_stay, h3B.1, hnbA]
  rfl

/-- Every instance in the second prism family `prism2Instance a b hab` is feasible
(met in 4 rounds). -/
theorem prism2_feasible (a b : Fin 3) (hab : a ≠ b) : (prism2Instance a b hab).Feasible := by
  rw [Instance.feasible_iff]
  let inst := prism2Instance a b hab
  let G := prism2G a b hab
  let c := thirdPort a b
  have hfl := prism2Instance_fields a b hab
  have hG : inst.graph = G.toPortGraph := hfl.1
  have hbA : inst.baseA = 0 := hfl.2.1
  have hbB : inst.baseB = 1 := hfl.2.2
  have hnbA : ∀ v (h : a.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨a.val, h⟩ = invA v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism2G_nbr a b hab v).1
  have hnbB : ∀ v (h : b.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨b.val, h⟩ = invB2 v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism2G_nbr a b hab v).2.1
  have hnbC : ∀ v (h : c.val < G.toPortGraph.deg v),
      G.toPortGraph.neighbor v ⟨c.val, h⟩ = invC2 v := fun v h ↦ by
    rw [G.neighbor_eq]; exact (prism2G_nbr a b hab v).2.2
  have haDeg : ∀ v, a.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact a.isLt
  have hbDeg : ∀ v, b.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact b.isLt
  have hcDeg : ∀ v, c.val < G.toPortGraph.deg v := fun v ↦ by rw [G.deg_eq]; exact c.isLt
  refine ⟨witnessAlg2 a b, (Instance.achievesRendezvous_iff inst (witnessAlg2 a b)).2 ⟨4, ?_⟩⟩
  -- Round 0 → 1: both take port `c` (`0 → 3`, `1 → 4`)
  have hh0A : (inst.runState (witnessAlg2 a b) 0).histA = [⟨3, none, false⟩] := by
    rw [Instance.runState_zero, execInit_histA, hG, G.deg_eq]
  have hh0B : (inst.runState (witnessAlg2 a b) 0).histB = [⟨3, none, false⟩] := by
    rw [Instance.runState_zero, execInit_histB, hG, G.deg_eq]
  have hp0A : (inst.runState (witnessAlg2 a b) 0).posA = 0 := by
    rw [Instance.runState_zero, execInit_posA, hbA]
  have hp0B : (inst.runState (witnessAlg2 a b) 0).posB = 1 := by
    rw [Instance.runState_zero, execInit_posB, hbB]
  have hm0 : (inst.runState (witnessAlg2 a b) 0).marked = ({0, 1} : Set (Fin 6)) := by
    rw [Instance.runState_zero, execInit_marked, hbA, hbB]
  have hact0A : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 0).histA = .move c.val := by
    rw [hh0A]; simp [witnessAlg2, safeHistMove, c]
  have hact0B : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 0).histB = .move c.val := by
    rw [hh0B]; simp [witnessAlg2, safeHistMove, c]
  have h1A := execMoveOne_move G.toPortGraph ({0, 1} : Set (Fin 6)) 0 (hcDeg 0)
  have h1B := execMoveOne_move G.toPortGraph ({0, 1} : Set (Fin 6)) 1 (hcDeg 1)
  have hpos1A : (inst.runState (witnessAlg2 a b) 1).posA = 3 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_posA, hG, hm0, hp0A, hact0A,
      h1A.1, hnbC]; rfl
  have hpos1B : (inst.runState (witnessAlg2 a b) 1).posB = 4 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_posB, hG, hm0, hp0B, hact0B,
      h1B.1, hnbC]; rfl
  have hmark1 : (inst.runState (witnessAlg2 a b) 1).marked = ({0, 1, 3, 4} : Set (Fin 6)) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_marked, hG, hm0, hp0A, hp0B,
      hact0A, hact0B, h1A.1, h1B.1, hnbC, hnbC]
    ext x; fin_cases x <;> simp [invC2]
  set o₁A := (execMoveOne G.toPortGraph ({0, 1} : Set (Fin 6)) 0 (.move c.val)).2
  set o₁B := (execMoveOne G.toPortGraph ({0, 1} : Set (Fin 6)) 1 (.move c.val)).2
  have hd1A : o₁A.degree = 3 := by rw [h1A.2.1, G.deg_eq]
  have hd1B : o₁B.degree = 3 := by rw [h1B.2.1, G.deg_eq]
  have hh1A : (inst.runState (witnessAlg2 a b) 1).histA = [⟨3, none, false⟩, o₁A] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_histA, hact0A, hh0A, hG,
      hm0, hp0A]; rfl
  have hh1B : (inst.runState (witnessAlg2 a b) 1).histB = [⟨3, none, false⟩, o₁B] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, Instance.runState_succ, execStep_histB, hact0B, hh0B, hG,
      hm0, hp0B]; rfl
  -- Round 1 → 2: both take port `a` (`3 → 1` marked, `4 → 5` unmarked)
  have hact1A : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 1).histA = .move a.val := by
    rw [hh1A]; simp [witnessAlg2, safeHistMove, hd1A, a.isLt]
  have hact1B : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 1).histB = .move a.val := by
    rw [hh1B]; simp [witnessAlg2, safeHistMove, hd1B, a.isLt]
  have h2A := execMoveOne_move G.toPortGraph ({0, 1, 3, 4} : Set (Fin 6)) 3 (haDeg 3)
  have h2B := execMoveOne_move G.toPortGraph ({0, 1, 3, 4} : Set (Fin 6)) 4 (haDeg 4)
  set o₂A := (execMoveOne G.toPortGraph ({0, 1, 3, 4} : Set (Fin 6)) 3 (.move a.val)).2
  set o₂B := (execMoveOne G.toPortGraph ({0, 1, 3, 4} : Set (Fin 6)) 4 (.move a.val)).2
  have hd2B : o₂B.degree = 3 := by rw [h2B.2.1, G.deg_eq]
  have hpos2A : (inst.runState (witnessAlg2 a b) 2).posA = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_posA, hG, hmark1, hpos1A,
      hact1A, h2A.1, hnbA]; rfl
  have hpos2B : (inst.runState (witnessAlg2 a b) 2).posB = 5 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_posB, hG, hmark1, hpos1B,
      hact1B, h2B.1, hnbA]; rfl
  have hh2A : (inst.runState (witnessAlg2 a b) 2).histA = [⟨3, none, false⟩, o₁A, o₂A] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_histA, hact1A, hh1A, hG,
      hmark1, hpos1A]; rfl
  have hh2B : (inst.runState (witnessAlg2 a b) 2).histB = [⟨3, none, false⟩, o₁B, o₂B] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Instance.runState_succ, execStep_histB, hact1B, hh1B, hG,
      hmark1, hpos1B]; rfl
  have hwm2A : o₂A.wasMarked = true := h2A.2.2.2.2 (by rw [hnbA]; simp [invA])
  have hwm2B : o₂B.wasMarked = false := by
    by_contra hne
    have hmem := h2B.2.2.2.1 (Bool.eq_true_of_not_eq_false hne)
    rw [hnbA] at hmem
    simp [invA] at hmem
  -- Round 2 → 3: `A` stays at `1`, `B` takes port `b` (`5 → 3`)
  have hact2A : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 2).histA = .stay := by
    rw [hh2A]; simp [witnessAlg2, hwm2A]
  have hact2B : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 2).histB = .move b.val := by
    rw [hh2B]; simp [witnessAlg2, hwm2B, safeHistMove, hd2B, b.isLt]
  have h3B := execMoveOne_move G.toPortGraph (inst.runState (witnessAlg2 a b) 2).marked 5 (hbDeg 5)
  set o₃B :=
    (execMoveOne G.toPortGraph (inst.runState (witnessAlg2 a b) 2).marked 5 (.move b.val)).2
  have hd3B : o₃B.degree = 3 := by rw [h3B.2.1, G.deg_eq]
  have hpos3A : (inst.runState (witnessAlg2 a b) 3).posA = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Instance.runState_succ, execStep_posA, hact2A, hpos2A,
      execMoveOne_stay]
  have hpos3B : (inst.runState (witnessAlg2 a b) 3).posB = 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Instance.runState_succ, execStep_posB, hact2B, hpos2B, hG,
      h3B.1, hnbB]; rfl
  -- Round 3 → 4: `A` stays at `1`, `B` takes port `a` (`3 → 1`)
  have hact3A : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 3).histA = .stay := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Instance.runState_succ, execStep_histA, hact2A, hh2A]
    simp [witnessAlg2, hwm2A]
  have hact3B : (witnessAlg2 a b).step (inst.runState (witnessAlg2 a b) 3).histB = .move a.val := by
    have h3 : inst.runState (witnessAlg2 a b) 3 =
        execStep inst.graph (witnessAlg2 a b) (inst.runState (witnessAlg2 a b) 2) :=
      Instance.runState_succ inst (witnessAlg2 a b) 2
    rw [h3, execStep_histB, hact2B, hh2B, hpos2B, hG]
    change (witnessAlg2 a b).step [⟨3, none, false⟩, o₁B, o₂B, o₃B] = .move a.val
    simp [witnessAlg2, safeHistMove, hwm2B, hd3B, a.isLt]
  have h4B := execMoveOne_move G.toPortGraph (inst.runState (witnessAlg2 a b) 3).marked 3 (haDeg 3)
  rw [show (4 : ℕ) = 3 + 1 from rfl, Instance.runState_succ, execStep_posA, execStep_posB, hact3A,
    hact3B, hpos3A, hpos3B, hG, execMoveOne_stay, h4B.1, hnbA]
  rfl

/-! ### `swap01`-invariance on `{a, b}`-only executions -/

/-- Helper: adding `{x, swap01 x}` to a `swap01`-invariant set preserves `swap01`-invariance. -/
private theorem swap01_union_pair (M : Set (Fin 6)) (hM : ∀ w, w ∈ M ↔ swap01 w ∈ M) (x : Fin 6) :
    ∀ w : Fin 6, w ∈ M ∪ {x, swap01 x} ↔ swap01 w ∈ M ∪ {x, swap01 x} := by
  have hinv := swap01_props.1
  intro w
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hw | rfl | rfl)
    · exact Or.inl ((hM w).1 hw)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (hinv x))
  · rintro (hw | hw | hw)
    · exact Or.inl ((hM w).2 hw)
    · exact Or.inr (Or.inr (by rw [← hw, hinv]))
    · exact Or.inr (Or.inl (by have := congrArg swap01 hw; simpa [hinv] using this))

/-- On `prism1Instance a b hab`, as long as `alg` never takes the third port `thirdPort a b` before
round `t`, agent `B` mirrors agent `A` via `swap01` with identical histories and a
`swap01`-invariant marked set. -/
theorem swap01_invariant_of_no_c (a b : Fin 3) (hab : a ≠ b) (alg : Algorithm) (t : ℕ)
    (hnoC : ∀ r < t,
      alg.step ((prism1Instance a b hab).runState alg r).histA ≠ .move (thirdPort a b).val) :
    let inst := prism1Instance a b hab
    (inst.runState alg t).histA = (inst.runState alg t).histB ∧
    (inst.runState alg t).posB = swap01 (inst.runState alg t).posA ∧
    ∀ w : Fin 6, w ∈ (inst.runState alg t).marked ↔ swap01 w ∈ (inst.runState alg t).marked := by
  dsimp only
  let G := prism1G a b hab
  have hgraph : (prism1Instance a b hab).graph = G.toPortGraph := (prism1Instance_fields a b hab).1
  have hsp := swap01_props
  have hts := thirdPort_spec hab
  induction t with
  | zero =>
      simp only [Instance.runState_zero, execInit_histA, execInit_histB, execInit_posA,
        execInit_posB, execInit_marked]
      refine ⟨rfl, rfl, fun w ↦ ?_⟩
      change w ∈ ({0, 1} : Set (Fin 6)) ↔ swap01 w ∈ ({0, 1} : Set (Fin 6))
      fin_cases w <;> simp [swap01]
  | succ t ih =>
      rcases ih (fun r hr ↦ hnoC r (Nat.lt_succ_of_lt hr)) with ⟨hh, hp, hM⟩
      have hactB : alg.step ((prism1Instance a b hab).runState alg t).histB =
          alg.step ((prism1Instance a b hab).runState alg t).histA := by rw [hh]
      have hneC := hnoC t (Nat.lt_succ_self t)
      simp only [Instance.runState_succ, execStep_histA, execStep_histB, execStep_posA,
        execStep_posB, execStep_marked, hgraph, hactB]
      cases hact : alg.step ((prism1Instance a b hab).runState alg t).histA with
      | stay =>
          have hA := execMoveOne_stay_obs G.toPortGraph
            ((prism1Instance a b hab).runState alg t).marked
            ((prism1Instance a b hab).runState alg t).posA
          have hB := execMoveOne_stay_obs G.toPortGraph
            ((prism1Instance a b hab).runState alg t).marked
            ((prism1Instance a b hab).runState alg t).posB
          have hobs : (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posA .stay).2 =
              (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posB .stay).2 := by
            apply Obs.ext
            · rw [hA.1, hB.1, G.deg_eq, G.deg_eq]
            · rw [hA.2.1, hB.2.1]
            · apply Bool.eq_iff_iff.2
              rw [hA.2.2, hB.2.2, hp]
              exact hM _
          refine ⟨by rw [hh, hobs], by simp [hp], ?_⟩
          simp only [execMoveOne_stay, hp]
          exact swap01_union_pair _ hM _
      | move p =>
          have hpA : p < G.toPortGraph.deg ((prism1Instance a b hab).runState alg t).posA := by
            rw [← hgraph]; exact (prism1Instance a b hab).step_valid_A alg t hact
          have hp3 : p < 3 := by rwa [G.deg_eq] at hpA
          have hpB : p < G.toPortGraph.deg ((prism1Instance a b hab).runState alg t).posB := by
            rw [G.deg_eq]; exact hp3
          have hneCp : (⟨p, hp3⟩ : Fin 3) ≠ thirdPort a b := fun heq ↦
            hneC (by rw [hact, ← heq])
          have hcomm : ∀ v, G.nbr ⟨p, hp3⟩ (swap01 v) = swap01 (G.nbr ⟨p, hp3⟩ v) := by
            intro v
            rcases hts.2.2 ⟨p, hp3⟩ with hp' | hp' | hp'
            · simp only [G, prism1G, hp', ↓reduceIte]
              exact (hsp.2.2.1 v).symm
            · simp only [G, prism1G, hp', hab.symm, ↓reduceIte]
              exact (hsp.2.2.2 v).symm
            · exact absurd hp' hneCp
          have hA := execMoveOne_move G.toPortGraph
            ((prism1Instance a b hab).runState alg t).marked
            ((prism1Instance a b hab).runState alg t).posA hpA
          have hB := execMoveOne_move G.toPortGraph
            ((prism1Instance a b hab).runState alg t).marked
            ((prism1Instance a b hab).runState alg t).posB hpB
          have hpos' : (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posB (.move p)).1 =
              swap01 (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posA (.move p)).1 := by
            rw [hA.1, hB.1, G.neighbor_eq, G.neighbor_eq, hp, hcomm]
          have hobs : (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posA (.move p)).2 =
              (execMoveOne G.toPortGraph ((prism1Instance a b hab).runState alg t).marked
                ((prism1Instance a b hab).runState alg t).posB (.move p)).2 := by
            apply Obs.ext
            · rw [hA.2.1, hB.2.1, G.deg_eq, G.deg_eq]
            · rw [hA.2.2.1, hB.2.2.1, G.enterPort_val, G.enterPort_val]
            · apply Bool.eq_iff_iff.2
              rw [hA.2.2.2, hB.2.2.2, G.neighbor_eq, G.neighbor_eq, hp, hcomm]
              exact hM _
          refine ⟨by rw [hh, hobs], hpos', ?_⟩
          rw [hpos']
          exact swap01_union_pair _ hM _

end Papers.arxiv_2608_08981
