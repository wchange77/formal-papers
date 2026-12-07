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

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Basic

/-!
# Synchronous Rendezvous Model with Footprints and Proposition 2.1

Formalization of the port-labeled graph model, synchronous deterministic anonymous agents with
permanent identical footprints, views, parallel runs, and Proposition 2.1
from Bibhuti Das, *Universal Rendezvous of Anonymous Agents with Footprints* (`arXiv:2608.08981`,
`main.tex:82-152`).

## Main definitions

- `PortGraph`: locally finite simple undirected graph with port bijections `0, …, deg v - 1`.
- `PortPath`, `PortGraph.followPath`, `PortPath.rev`, `PortGraph.view`, `PortGraph.Symmetric`,
  `PortGraph.pathsOfLength`: port-pair walks, views, symmetry, and lexicographically ordered
  `k`-length path enumeration.
- `Instance`: finite or countably infinite connected port-labeled graph with distinct bases.
- `Action`, `Obs`, `Algorithm`, `Algorithm.ofMachine`: deterministic anonymous agents with local
  observations and degree-valid moves.
- `ExecState`, `Instance.runState`, `Instance.AchievesRendezvous`, `Instance.Feasible`,
  `IsUniversal`: synchronous execution semantics in the footprint model.
- `PortGraph.parallelMarkedBefore`, `PortGraph.footprintStatusA`, `PortGraph.footprintStatusB`:
  parallel run `[G, u, v, π]` and footprint status.

## Main results

- `proposition_condition`: Proposition 2.1 (`\label{condition}`, `main.tex:143-152`).
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Port-labeled graphs -/

/-- A locally finite simple undirected graph equipped with a port numbering
`0, 1, …, deg v - 1` at each vertex `v`. -/
structure PortGraph (V : Type*) where
  /-- The underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- The finite degree of each vertex. -/
  deg : V → ℕ
  /-- At each vertex `v`, a bijection between its neighbors and ports `0, …, deg v - 1`. -/
  portEquiv : ∀ v : V, graph.neighborSet v ≃ Fin (deg v)

namespace PortGraph

variable {V : Type*} (G : PortGraph V)

/-- The neighbor of `v` reached by leaving via port `p`. -/
def neighbor (v : V) (p : Fin (G.deg v)) : V :=
  ((G.portEquiv v).symm p).1

/-- Moving along any port `p` at `v` traverses an edge of the underlying graph. -/
theorem adj_neighbor (v : V) (p : Fin (G.deg v)) : G.graph.Adj v (G.neighbor v p) :=
  ((G.portEquiv v).symm p).2

/-- Evaluation of `neighbor` via the inverse of `portEquiv`. -/
theorem neighbor_eq_symm_val (v : V) (p : Fin (G.deg v)) :
    G.neighbor v p = ((G.portEquiv v).symm p).1 := by
  simp [neighbor]

/-- The port number by which an agent enters `G.neighbor v p` after leaving `v` via port `p`. -/
def enterPort (v : V) (p : Fin (G.deg v)) : Fin (G.deg (G.neighbor v p)) :=
  G.portEquiv (G.neighbor v p) ⟨v, (G.adj_neighbor v p).symm⟩

/-- Evaluation of `enterPort` via `portEquiv`. -/
theorem enterPort_eq_portEquiv (v : V) (p : Fin (G.deg v)) :
    G.enterPort v p = G.portEquiv (G.neighbor v p) ⟨v, (G.adj_neighbor v p).symm⟩ := by
  simp [enterPort]

/-- Following the entering port from `G.neighbor v p` returns to `v`. -/
@[simp]
theorem neighbor_enterPort (v : V) (p : Fin (G.deg v)) :
    G.neighbor (G.neighbor v p) (G.enterPort v p) = v := by
  unfold neighbor enterPort
  exact congrArg Subtype.val ((G.portEquiv _).symm_apply_apply _)

/-- Helper for cast-free port comparison after identifying two endpoints. -/
private theorem portEquiv_val_congr {x y z : V} (hxy : x = y)
    (hx : z ∈ G.graph.neighborSet x) (hy : z ∈ G.graph.neighborSet y) :
    (G.portEquiv x ⟨z, hx⟩).val = (G.portEquiv y ⟨z, hy⟩).val := by
  subst hxy
  rfl

/-- The entering port when returning from `G.neighbor v p` via `G.enterPort v p` is `p`. -/
@[simp]
theorem enterPort_enterPort_val (v : V) (p : Fin (G.deg v)) :
    (G.enterPort (G.neighbor v p) (G.enterPort v p)).val = p.val := by
  have h1 : G.neighbor (G.neighbor v p) (G.enterPort v p) = v := G.neighbor_enterPort v p
  have h2 : (G.portEquiv v) ⟨G.neighbor v p, G.adj_neighbor v p⟩ = p := by
    unfold neighbor
    exact (G.portEquiv v).apply_symm_apply p
  exact (G.portEquiv_val_congr h1 _ (G.adj_neighbor v p)).trans (congrArg Fin.val h2)

/-- Neighbors reached via distinct ports at `v` are distinct. -/
theorem neighbor_injective (v : V) : Function.Injective (G.neighbor v) := by
  intro p₁ p₂ h
  apply (G.portEquiv v).symm.injective
  exact Subtype.ext h

/-- A single edge traversal with known endpoint and entering port uniquely determines the source
vertex. -/
theorem eq_of_neighbor_eq_of_enterPort_eq {u v : V}
    {pu : Fin (G.deg u)} {pv : Fin (G.deg v)}
    (hn : G.neighbor u pu = G.neighbor v pv)
    (he : (G.enterPort u pu).val = (G.enterPort v pv).val) : u = v := by
  have h1 := G.neighbor_enterPort u pu
  have h2 := G.neighbor_enterPort v pv
  rw [← h1, ← h2]
  have hcast : ∀ {x y : V} (hxy : x = y) (px : Fin (G.deg x)) (py : Fin (G.deg y)),
      px.val = py.val → G.neighbor x px = G.neighbor y py := by
    rintro x _ rfl px py hval
    have : px = py := Fin.ext hval
    rw [this]
  exact hcast hn (G.enterPort u pu) (G.enterPort v pv) he

/-- Every vertex in a connected graph with at least two distinct vertices has degree at least `1`.
-/
theorem one_le_deg_of_connected (hconn : G.graph.Connected) {a b : V} (hab : a ≠ b) (v : V) :
    1 ≤ G.deg v := by
  have hex : ∃ w : V, w ≠ v := by
    by_cases h : a = v
    · exact ⟨b, fun hb ↦ hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  rcases hex with ⟨w, hwv⟩
  obtain ⟨walk⟩ := hconn v w
  cases walk with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hadj _ =>
      have hu : u ∈ G.graph.neighborSet v := hadj
      have hlt := (G.portEquiv v ⟨u, hu⟩).isLt
      omega

end PortGraph

/-! ### Port-pair paths, reverse paths, views, and lexicographic order -/

/-- A path (walk) in a port-labeled graph represented as a sequence of `(outPort, inPort)` pairs
`(p₁, q₁), …, (pₖ, qₖ)`. -/
abbrev PortPath := List (ℕ × ℕ)

namespace PortPath

/-- Strict lexicographic order on port-pair sequences `(p₁, q₁, …, pₖ, qₖ)`. -/
def lt : PortPath → PortPath → Prop
  | [], _ :: _ => True
  | [], [] => False
  | _ :: _, [] => False
  | (p₁, q₁) :: r₁, (p₂, q₂) :: r₂ =>
      p₁ < p₂ ∨ (p₁ = p₂ ∧ (q₁ < q₂ ∨ (q₁ = q₂ ∧ lt r₁ r₂)))

/-- Decidability of `PortPath.lt`. -/
def decLt : ∀ π₁ π₂ : PortPath, Decidable (lt π₁ π₂)
  | [], _ :: _ => isTrue trivial
  | [], [] => isFalse id
  | _ :: _, [] => isFalse id
  | (p₁, q₁) :: r₁, (p₂, q₂) :: r₂ =>
      let _ := decLt r₁ r₂
      inferInstanceAs (Decidable (p₁ < p₂ ∨ (p₁ = p₂ ∧ (q₁ < q₂ ∨ (q₁ = q₂ ∧ lt r₁ r₂)))))

instance instDecidableLt : DecidableRel lt := decLt

/-- `PortPath.lt` is irreflexive. -/
theorem lt_irrefl : ∀ π : PortPath, ¬ lt π π
  | [] => id
  | (p, q) :: r => by
      simp only [lt, lt_self_iff_false, true_and, false_or]
      exact lt_irrefl r

/-- `PortPath.lt` is transitive. -/
theorem lt_trans : ∀ {π₁ π₂ π₃ : PortPath}, lt π₁ π₂ → lt π₂ π₃ → lt π₁ π₃
  | [], _ :: _, _ :: _, _, _ => trivial
  | (p₁, q₁) :: r₁, (p₂, q₂) :: r₂, (p₃, q₃) :: r₃, h12, h23 => by
      simp only [lt] at h12 h23 ⊢
      rcases h12 with hp12 | ⟨rfl, hq12 | ⟨rfl, hr12⟩⟩
      · rcases h23 with hp23 | ⟨rfl, _⟩
        · exact Or.inl (Nat.lt_trans hp12 hp23)
        · exact Or.inl hp12
      · rcases h23 with hp23 | ⟨rfl, hq23 | ⟨rfl, _⟩⟩
        · exact Or.inl hp23
        · exact Or.inr ⟨rfl, Or.inl (Nat.lt_trans hq12 hq23)⟩
        · exact Or.inr ⟨rfl, Or.inl hq12⟩
      · rcases h23 with hp23 | ⟨rfl, hq23 | ⟨rfl, hr23⟩⟩
        · exact Or.inl hp23
        · exact Or.inr ⟨rfl, Or.inl hq23⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, lt_trans hr12 hr23⟩⟩

/-- `PortPath.lt` is trichotomous. -/
theorem lt_trichotomy : ∀ π₁ π₂ : PortPath, lt π₁ π₂ ∨ π₁ = π₂ ∨ lt π₂ π₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | (p₁, q₁) :: r₁, (p₂, q₂) :: r₂ => by
      rcases Nat.lt_trichotomy p₁ p₂ with hp | rfl | hp
      · exact Or.inl (Or.inl hp)
      · rcases Nat.lt_trichotomy q₁ q₂ with hq | rfl | hq
        · exact Or.inl (Or.inr ⟨rfl, Or.inl hq⟩)
        · rcases lt_trichotomy r₁ r₂ with hr | rfl | hr
          · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hr⟩⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hr⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hq⟩))
      · exact Or.inr (Or.inr (Or.inl hp))

/-- Two lists strictly sorted by `PortPath.lt` with identical elements are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List PortPath}
    (h1 : l₁.Pairwise lt) (h2 : l₂.Pairwise lt) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons y ys =>
          have : y ∈ ([] : List PortPath) := (hmem y).2 List.mem_cons_self
          simp at this
  | cons x xs ih =>
      cases l₂ with
      | nil =>
          have : x ∈ ([] : List PortPath) := (hmem x).1 List.mem_cons_self
          simp at this
      | cons y ys =>
          rw [List.pairwise_cons] at h1 h2
          have hxy : x = y := by
            rcases lt_trichotomy x y with hlt | heq | hgt
            · have hx2 : x ∈ y :: ys := (hmem x).1 List.mem_cons_self
              rcases List.mem_cons.1 hx2 with rfl | hxys
              · exact absurd hlt (lt_irrefl x)
              · exact absurd (lt_trans hlt (h2.1 x hxys)) (lt_irrefl x)
            · exact heq
            · have hy1 : y ∈ x :: xs := (hmem y).2 List.mem_cons_self
              rcases List.mem_cons.1 hy1 with rfl | hyxs
              · exact absurd hgt (lt_irrefl y)
              · exact absurd (lt_trans hgt (h1.1 y hyxs)) (lt_irrefl y)
          subst hxy
          congr 1
          apply ih h1.2 h2.2
          intro z
          constructor
          · intro hz
            have hz2 : z ∈ x :: ys := (hmem z).1 (List.mem_cons_of_mem x hz)
            rcases List.mem_cons.1 hz2 with rfl | hzys
            · exact absurd (h1.1 z hz) (lt_irrefl z)
            · exact hzys
          · intro hz
            have hz1 : z ∈ x :: xs := (hmem z).2 (List.mem_cons_of_mem x hz)
            rcases List.mem_cons.1 hz1 with rfl | hzxs
            · exact absurd (h2.1 z hz) (lt_irrefl z)
            · exact hzxs

/-- The reverse path `rev(π) = (qₖ, pₖ, …, q₁, p₁)` of `π = (p₁, q₁, …, pₖ, qₖ)`. -/
def rev (π : PortPath) : PortPath :=
  (π.map Prod.swap).reverse

/-- Reversing a path preserves its length. -/
@[simp]
theorem length_rev (π : PortPath) : π.rev.length = π.length := by
  simp [rev]

/-- Reversing a path is involutive. -/
@[simp]
theorem rev_rev (π : PortPath) : π.rev.rev = π := by
  simp [rev, List.map_reverse, List.map_map]

/-- Reversing a concatenation reverses the order of components. -/
theorem rev_append (π₁ π₂ : PortPath) : (π₁ ++ π₂).rev = π₂.rev ++ π₁.rev := by
  simp [rev, List.map_append, List.reverse_append]

/-- The outgoing ports of `π.rev` are the reversed incoming ports of `π`. -/
theorem map_fst_rev (π : PortPath) : π.rev.map Prod.fst = π.reverse.map Prod.snd := by
  simp [rev, List.map_reverse, List.map_map, Function.comp_def]

end PortPath

namespace PortGraph

variable {V : Type*}

/-- Follow a port-pair path `π` starting at vertex `v`, returning `some w` if `π` is valid from `v`
and ends at `w`, or `none` otherwise. -/
def followPath (G : PortGraph V) : V → PortPath → Option V
  | v, [] => some v
  | v, (p, q) :: rest =>
      if hp : p < G.deg v then
        if (G.enterPort v ⟨p, hp⟩).val = q then
          followPath G (G.neighbor v ⟨p, hp⟩) rest
        else
          none
      else
        none

/-- Following the empty path stays at `v`. -/
@[simp]
theorem followPath_nil (G : PortGraph V) (v : V) : G.followPath v [] = some v := by
  simp [followPath]

/-- Unfolding `followPath` on a nonempty path. -/
theorem followPath_cons (G : PortGraph V) (v : V) (p q : ℕ) (rest : PortPath) :
    G.followPath v ((p, q) :: rest) =
      if hp : p < G.deg v then
        if (G.enterPort v ⟨p, hp⟩).val = q then
          G.followPath (G.neighbor v ⟨p, hp⟩) rest
        else
          none
      else
        none := by
  rw [followPath]

/-- Following a concatenated path equals following the first part and then the second. -/
theorem followPath_append (G : PortGraph V) (v : V) (π₁ π₂ : PortPath) :
    G.followPath v (π₁ ++ π₂) = (G.followPath v π₁).bind (fun w ↦ G.followPath w π₂) := by
  induction π₁ generalizing v with
  | nil => simp [followPath]
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      simp only [List.cons_append, followPath_cons]
      split_ifs with hp hq
      · exact ih (G.neighbor v ⟨p, hp⟩)
      · rfl
      · rfl

/-- Predicate asserting that `π` is a valid path starting at `v` in `G`. -/
def IsValidPath (G : PortGraph V) (v : V) (π : PortPath) : Prop :=
  (G.followPath v π).isSome

/-- `π` is valid from `v` iff `G.followPath v π = some w` for some vertex `w`. -/
theorem isValidPath_iff_exists (G : PortGraph V) (v : V) (π : PortPath) :
    G.IsValidPath v π ↔ ∃ w, G.followPath v π = some w :=
  Option.isSome_iff_exists

/-- Every prefix of a valid path is valid. -/
theorem isValidPath_of_prefix (G : PortGraph V) {v : V} {π₁ π₂ : PortPath}
    (hpre : π₁ <+: π₂) (hval : G.IsValidPath v π₂) : G.IsValidPath v π₁ := by
  rcases hpre with ⟨suf, rfl⟩
  rw [isValidPath_iff_exists, followPath_append] at hval
  rcases hval with ⟨w, hw⟩
  cases h1 : G.followPath v π₁ with
  | none => simp [h1] at hw
  | some u => exact (G.isValidPath_iff_exists v π₁).2 ⟨u, h1⟩

/-- Following the same port-pair path `π` from two vertices to the same endpoint forces the starting
vertices to be equal. -/
theorem eq_of_followPath_eq (G : PortGraph V) {u v w : V} {π : PortPath}
    (hu : G.followPath u π = some w) (hv : G.followPath v π = some w) : u = v := by
  induction π generalizing u v with
  | nil =>
      simp only [followPath_nil, Option.some.injEq] at hu hv
      exact hu.trans hv.symm
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      rw [followPath_cons] at hu hv
      split_ifs at hu with hpu hqu
      · split_ifs at hv with hpv hqv
        · have hn : G.neighbor u ⟨p, hpu⟩ = G.neighbor v ⟨p, hpv⟩ := ih hu hv
          exact G.eq_of_neighbor_eq_of_enterPort_eq hn (hqu.trans hqv.symm)

/-- Reversing a valid path from `v` to `w` yields a valid path from `w` to `v`. -/
theorem followPath_rev (G : PortGraph V) {v w : V} {π : PortPath}
    (h : G.followPath v π = some w) : G.followPath w (PortPath.rev π) = some v := by
  induction π generalizing v with
  | nil =>
      simp only [followPath_nil, Option.some.injEq] at h
      subst h
      simp [PortPath.rev]
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      rw [followPath_cons] at h
      split_ifs at h with hp hq
      · have hrest := ih h
        have hrev : PortPath.rev ((p, q) :: rest) = PortPath.rev rest ++ [(q, p)] := by
          simp [PortPath.rev]
        rw [hrev, followPath_append, hrest]
        simp only [Option.bind_some]
        rw [followPath_cons]
        have hqlt : q < G.deg (G.neighbor v ⟨p, hp⟩) := by
          rw [← hq]
          exact (G.enterPort v ⟨p, hp⟩).isLt
        have hqeq : (⟨q, hqlt⟩ : Fin (G.deg (G.neighbor v ⟨p, hp⟩))) = G.enterPort v ⟨p, hp⟩ :=
          Fin.ext hq.symm
        simp only [hqlt, ↓reduceDIte]
        rw [hqeq, G.enterPort_enterPort_val, G.neighbor_enterPort]
        simp

/-- A walk in the underlying `SimpleGraph` induces a valid `PortPath` of the same length with the
same endpoint. -/
theorem exists_portPath_of_walk (G : PortGraph V) {u v : V} (walk : G.graph.Walk u v) :
    ∃ π : PortPath, π.length = walk.length ∧ G.followPath u π = some v := by
  induction walk with
  | nil => exact ⟨[], rfl, G.followPath_nil _⟩
  | @cons a b c hadj rest ih =>
      rcases ih with ⟨π, hlen, hfol⟩
      let p : Fin (G.deg a) := G.portEquiv a ⟨b, hadj⟩
      have hnb : G.neighbor a p = b := by
        unfold neighbor
        simp [p]
      refine ⟨(p.val, (G.enterPort a p).val) :: π, by simp [hlen], ?_⟩
      rw [followPath_cons]
      simp only [p.isLt, ↓reduceDIte, ↓reduceIte]
      change G.followPath (G.neighbor a p) π = some c
      rw [hnb]
      exact hfol

/-- A valid `PortPath` from `u` to `v` induces a walk of the same length in the underlying
`SimpleGraph`. -/
theorem exists_walk_of_followPath (G : PortGraph V) {u v : V} {π : PortPath}
    (h : G.followPath u π = some v) :
    ∃ walk : G.graph.Walk u v, walk.length = π.length := by
  induction π generalizing u with
  | nil =>
      simp only [followPath_nil, Option.some.injEq] at h
      subst h
      exact ⟨.nil, rfl⟩
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      rw [followPath_cons] at h
      split_ifs at h with hp hq
      · rcases ih h with ⟨walk, hlen⟩
        exact ⟨.cons (G.adj_neighbor u ⟨p, hp⟩) walk, by simp [hlen]⟩

/-- The view `𝒱(v, G)` from vertex `v` in `G`: the prefix-closed set of all valid paths
starting at `v`. -/
def view (G : PortGraph V) (v : V) : Set PortPath :=
  { π | G.IsValidPath v π }

/-- Two vertices `u` and `v` are symmetric iff their views coincide: `𝒱(u, G) = 𝒱(v, G)`. -/
def Symmetric (G : PortGraph V) (u v : V) : Prop :=
  G.view u = G.view v

/-- Two vertices are symmetric iff they have the same valid port-pair paths. -/
theorem symmetric_iff (G : PortGraph V) (u v : V) :
    G.Symmetric u v ↔ ∀ π : PortPath, G.IsValidPath u π ↔ G.IsValidPath v π := by
  simp only [Symmetric, view, Set.ext_iff, Set.mem_ofPred_eq]

/-- Symmetry is reflexive. -/
theorem symmetric_refl (G : PortGraph V) (v : V) : G.Symmetric v v := by
  rw [Symmetric]

/-- Symmetry is symmetric. -/
theorem symmetric_symm (G : PortGraph V) {u v : V} (h : G.Symmetric u v) : G.Symmetric v u :=
  h.symm

/-- Symmetric vertices have equal degrees. -/
theorem deg_eq_of_symmetric (G : PortGraph V) {u v : V} (h : G.Symmetric u v) :
    G.deg u = G.deg v := by
  have hlt : ∀ a b : V, G.Symmetric a b → G.deg a ≤ G.deg b := by
    intro a b hab
    by_contra hgt
    have hba : G.deg b < G.deg a := Nat.lt_of_not_ge hgt
    let p : Fin (G.deg a) := ⟨G.deg b, hba⟩
    have hmem : [(p.val, (G.enterPort a p).val)] ∈ G.view a := by
      change G.IsValidPath a [(p.val, (G.enterPort a p).val)]
      rw [IsValidPath, followPath_cons]
      simp [p.isLt]
    rw [hab] at hmem
    change G.IsValidPath b [(p.val, (G.enterPort a p).val)] at hmem
    rw [IsValidPath, followPath_cons] at hmem
    simp [p] at hmem
  exact Nat.le_antisymm (hlt u v h) (hlt v u h.symm)

/-- Following the same valid path from symmetric vertices leads to symmetric vertices. -/
theorem symmetric_of_followPath (G : PortGraph V) {u v u' v' : V} {π : PortPath}
    (hsym : G.Symmetric u v)
    (hu : G.followPath u π = some u') (hv : G.followPath v π = some v') :
    G.Symmetric u' v' := by
  ext σ
  change G.IsValidPath u' σ ↔ G.IsValidPath v' σ
  have h1 : G.IsValidPath u' σ ↔ G.IsValidPath u (π ++ σ) := by
    simp [IsValidPath, followPath_append, hu]
  have h2 : G.IsValidPath v' σ ↔ G.IsValidPath v (π ++ σ) := by
    simp [IsValidPath, followPath_append, hv]
  rw [h1, h2]
  exact Set.ext_iff.1 hsym (π ++ σ)

/-- Symmetric vertices have identical entering ports along any shared outgoing port `p`. -/
theorem enterPort_eq_of_symmetric (G : PortGraph V) {u v : V} (hsym : G.Symmetric u v)
    (p : ℕ) (hu : p < G.deg u) (hv : p < G.deg v) :
    (G.enterPort u ⟨p, hu⟩).val = (G.enterPort v ⟨p, hv⟩).val := by
  have hmem : [(p, (G.enterPort u ⟨p, hu⟩).val)] ∈ G.view u := by
    change G.IsValidPath u [(p, (G.enterPort u ⟨p, hu⟩).val)]
    rw [IsValidPath, followPath_cons]
    simp [hu]
  rw [hsym] at hmem
  change G.IsValidPath v [(p, (G.enterPort u ⟨p, hu⟩).val)] at hmem
  rw [IsValidPath, followPath_cons] at hmem
  simp only [hv, ↓reduceDIte] at hmem
  by_contra hne
  have hne' : (G.enterPort v ⟨p, hv⟩).val ≠ (G.enterPort u ⟨p, hu⟩).val := Ne.symm hne
  simp [hne'] at hmem

/-- Follow a sequence of outgoing port numbers from `v`. -/
def followOutPorts (G : PortGraph V) : V → List ℕ → Option V
  | v, [] => some v
  | v, p :: rest =>
      if hp : p < G.deg v then
        followOutPorts G (G.neighbor v ⟨p, hp⟩) rest
      else
        none

/-- Lift a sequence of outgoing port numbers starting at `v` to its unique port-pair path. -/
def toPortPath (G : PortGraph V) : V → List ℕ → Option PortPath
  | _, [] => some []
  | v, p :: rest =>
      if hp : p < G.deg v then
        (toPortPath G (G.neighbor v ⟨p, hp⟩) rest).map fun π ↦
          (p, (G.enterPort v ⟨p, hp⟩).val) :: π
      else
        none

/-- `toPortPath` on the empty port list returns `some []`. -/
@[simp]
theorem toPortPath_nil (G : PortGraph V) (v : V) : G.toPortPath v [] = some [] := by
  simp [toPortPath]

/-- Unfolding `toPortPath` on a nonempty outgoing-port list. -/
theorem toPortPath_cons (G : PortGraph V) (v : V) (p : ℕ) (rest : List ℕ) :
    G.toPortPath v (p :: rest) =
      if hp : p < G.deg v then
        (G.toPortPath (G.neighbor v ⟨p, hp⟩) rest).map fun π ↦
          (p, (G.enterPort v ⟨p, hp⟩).val) :: π
      else
        none := by
  rw [toPortPath]

/-- A lifted port-pair path follows to the exact same vertex as `followOutPorts`. -/
theorem followPath_of_toPortPath (G : PortGraph V) {v : V} {ps : List ℕ} {π : PortPath}
    (h : G.toPortPath v ps = some π) :
    G.followPath v π = G.followOutPorts v ps ∧ π.length = ps.length := by
  induction ps generalizing v π with
  | nil =>
      rw [toPortPath] at h
      injection h with hπ
      subst hπ
      exact ⟨by simp [followPath, followOutPorts], rfl⟩
  | cons p rest ih =>
      rw [toPortPath] at h
      split_ifs at h with hp
      · cases hr : G.toPortPath (G.neighbor v ⟨p, hp⟩) rest with
        | none => simp [hr] at h
        | some π' =>
            simp only [hr, Option.map_some, Option.some.injEq] at h
            subst h
            rcases ih hr with ⟨hf, hl⟩
            refine ⟨?_, by simp [hl]⟩
            rw [followPath_cons, followOutPorts]
            simp only [hp, ↓reduceDIte, ↓reduceIte]
            exact hf

/-- Extracting outgoing ports from a valid `PortPath` recovers the path via `toPortPath`. -/
theorem toPortPath_map_fst (G : PortGraph V) {v : V} {π : PortPath} (hval : G.IsValidPath v π) :
    G.toPortPath v (π.map Prod.fst) = some π := by
  induction π generalizing v with
  | nil => simp
  | cons pq rest ih =>
      rcases pq with ⟨p, q⟩
      rw [IsValidPath, followPath_cons] at hval
      split_ifs at hval with hp hq
      · simp only [List.map_cons]
        rw [toPortPath]
        simp only [hp, ↓reduceDIte, ih hval, Option.map_some, hq]
      · simp at hval
      · simp at hval

/-- All valid paths of length `k` starting at `v`, enumerated in strictly increasing
lexicographic order. -/
def pathsOfLength (G : PortGraph V) (v : V) : ℕ → List PortPath
  | 0 => [[]]
  | k + 1 =>
      (List.finRange (G.deg v)).flatMap fun p ↦
        (pathsOfLength G (G.neighbor v p) k).map fun rest ↦
          (p.val, (G.enterPort v p).val) :: rest

/-- `pathsOfLength` at length `0` is `[[]]`. -/
@[simp]
theorem pathsOfLength_zero (G : PortGraph V) (v : V) : G.pathsOfLength v 0 = [[]] := by
  simp [pathsOfLength]

/-- Recursive equation for `pathsOfLength` at `k + 1`. -/
theorem pathsOfLength_succ (G : PortGraph V) (v : V) (k : ℕ) :
    G.pathsOfLength v (k + 1) =
      (List.finRange (G.deg v)).flatMap fun p ↦
        (G.pathsOfLength (G.neighbor v p) k).map fun rest ↦
          (p.val, (G.enterPort v p).val) :: rest := by
  rw [pathsOfLength]

/-- `π` belongs to `G.pathsOfLength v k` iff `π` is a valid path of length `k` starting at `v`. -/
theorem mem_pathsOfLength (G : PortGraph V) (v : V) (k : ℕ) (π : PortPath) :
    π ∈ G.pathsOfLength v k ↔ π.length = k ∧ G.IsValidPath v π := by
  induction k generalizing v π with
  | zero =>
      cases π with
      | nil => simp [pathsOfLength, IsValidPath]
      | cons _ _ => simp [pathsOfLength]
  | succ k ih =>
      cases π with
      | nil =>
          simp [pathsOfLength]
      | cons pq rest =>
          rcases pq with ⟨p, q⟩
          simp only [pathsOfLength, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_map, List.cons.injEq, Prod.mk.injEq, List.length_cons, Nat.succ.injEq]
          constructor
          · rintro ⟨pf, π', hmem, ⟨rfl, rfl⟩, rfl⟩
            rcases (ih (G.neighbor v pf) π').1 hmem with ⟨hlen, hval⟩
            refine ⟨hlen, ?_⟩
            rw [IsValidPath, followPath_cons]
            simp only [pf.isLt, ↓reduceDIte, ↓reduceIte]
            exact hval
          · rintro ⟨hlen, hval⟩
            rw [IsValidPath, followPath_cons] at hval
            split_ifs at hval with hp hq
            · refine ⟨⟨p, hp⟩, rest, (ih (G.neighbor v ⟨p, hp⟩) rest).2 ⟨hlen, hval⟩, ?_, rfl⟩
              exact ⟨rfl, hq⟩
            · simp at hval
            · simp at hval

/-- `G.pathsOfLength v k` is strictly sorted in lexicographic order. -/
theorem pairwise_lt_pathsOfLength (G : PortGraph V) (v : V) (k : ℕ) :
    (G.pathsOfLength v k).Pairwise PortPath.lt := by
  induction k generalizing v with
  | zero => simp [pathsOfLength]
  | succ k ih =>
      rw [pathsOfLength]
      have hfin : (List.finRange (G.deg v)).Pairwise (fun a b ↦ a.val < b.val) := by
        simpa using List.pairwise_lt_finRange (G.deg v)
      rw [List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro p _
        rw [List.pairwise_map]
        exact (ih (G.neighbor v p)).imp fun h ↦ Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩
      · refine hfin.imp ?_
        intro p₁ p₂ hlt x hx y hy
        rw [List.mem_map] at hx hy
        rcases hx with ⟨r₁, _, rfl⟩
        rcases hy with ⟨r₂, _, rfl⟩
        exact Or.inl hlt

/-- Symmetric vertices have identical lexicographically ordered `k`-length path lists. -/
theorem pathsOfLength_eq_of_symmetric (G : PortGraph V) {u v : V}
    (hsym : G.Symmetric u v) (k : ℕ) :
    G.pathsOfLength u k = G.pathsOfLength v k := by
  apply PortPath.eq_of_pairwise_lt_of_mem_iff
    (G.pairwise_lt_pathsOfLength u k) (G.pairwise_lt_pathsOfLength v k)
  intro π
  rw [G.mem_pathsOfLength u k π, G.mem_pathsOfLength v k π]
  have hv : G.IsValidPath u π ↔ G.IsValidPath v π := Set.ext_iff.1 hsym π
  rw [hv]

/-- If every vertex has degree at least `1`, there is at least one valid path of every length `k`
starting at any vertex `v`. -/
theorem one_le_length_pathsOfLength (G : PortGraph V) (hdeg : ∀ x : V, 1 ≤ G.deg x)
    (v : V) (k : ℕ) :
    1 ≤ (G.pathsOfLength v k).length := by
  induction k generalizing v with
  | zero => simp [pathsOfLength]
  | succ k ih =>
      have hp0 : 0 < G.deg v := hdeg v
      have hne : (G.pathsOfLength (G.neighbor v ⟨0, hp0⟩) k).length ≥ 1 :=
        ih (G.neighbor v ⟨0, hp0⟩)
      have hmem : ∃ π, π ∈ G.pathsOfLength v (k + 1) := by
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hne)
        refine ⟨(0, (G.enterPort v ⟨0, hp0⟩).val) :: r, ?_⟩
        simp only [pathsOfLength, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨⟨0, hp0⟩, r, hr, rfl⟩
      rcases hmem with ⟨π, hπ⟩
      exact List.length_pos_of_mem hπ

/-- Any valid path can be extended by `m` arbitrary steps when every vertex has degree `≥ 1`. -/
theorem exists_extend_path (G : PortGraph V) (hdeg : ∀ x : V, 1 ≤ G.deg x) {v w : V} {π : PortPath}
    (h : G.followPath v π = some w) (m : ℕ) :
    ∃ σ : PortPath, σ.length = π.length + m ∧ π <+: σ ∧ G.IsValidPath v σ := by
  have hpos := G.one_le_length_pathsOfLength hdeg w m
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
  rcases (G.mem_pathsOfLength w m τ).1 hτ with ⟨hτlen, hτval⟩
  refine ⟨π ++ τ, by simp [hτlen], List.prefix_append π τ, ?_⟩
  rw [IsValidPath, followPath_append, h]
  exact hτval

end PortGraph

/-! ### Rendezvous instances, anonymous algorithms, and synchronous execution -/

/-- An instance `(G, u, v)` of the synchronous rendezvous problem on a finite or countably
infinite connected port-labeled graph with distinct initial bases `u ≠ v`. -/
structure Instance (V : Type*) where
  /-- The underlying port-labeled graph. -/
  graph : PortGraph V
  /-- The vertex set is finite or countably infinite. -/
  countable : Countable V
  /-- The underlying simple graph is connected. -/
  connected : graph.graph.Connected
  /-- Initial base of agent `A`. -/
  baseA : V
  /-- Initial base of agent `B`. -/
  baseB : V
  /-- The two agents start at distinct vertices. -/
  base_ne : baseA ≠ baseB

namespace Instance

variable {V : Type*} (inst : Instance V)

/-- Every vertex of a rendezvous instance has degree at least `1`. -/
theorem one_le_deg (v : V) : 1 ≤ inst.graph.deg v :=
  inst.graph.one_le_deg_of_connected inst.connected inst.base_ne v

/-- The graph distance between `baseA` and `baseB` is positive. -/
theorem dist_pos : 0 < inst.graph.graph.dist inst.baseA inst.baseB :=
  inst.connected.pos_dist_of_ne inst.base_ne

/-- There exists a shortest valid `PortPath` from `baseA` to `baseB`. -/
theorem exists_shortest_portPath :
    ∃ π : PortPath,
      π.length = inst.graph.graph.dist inst.baseA inst.baseB ∧
      inst.graph.followPath inst.baseA π = some inst.baseB := by
  obtain ⟨walk, hlen⟩ := inst.connected.exists_walk_length_eq_dist inst.baseA inst.baseB
  obtain ⟨π, hπlen, hπfol⟩ := inst.graph.exists_portPath_of_walk walk
  exact ⟨π, hπlen.trans hlen, hπfol⟩

end Instance

/-- Action chosen by an agent in a synchronous round: either stay at the current node or traverse
a chosen outgoing port. -/
inductive Action where
  /-- Stay at the current node for this round. -/
  | stay
  /-- Move to the neighbor connected via outgoing port `port`. -/
  | move (port : ℕ)
  deriving DecidableEq

/-- Local observation received by an agent at the start of a round (round `0` or upon arrival /
staying). -/
@[ext]
structure Obs where
  /-- Degree of the currently occupied node. -/
  degree : ℕ
  /-- Entering port number (`none` at round `0` or after staying; `some q` after moving). -/
  inPort : Option ℕ
  /-- Whether the currently occupied node already had a footprint before this round's visit. -/
  wasMarked : Bool
  deriving DecidableEq

/-- A deterministic anonymous rendezvous algorithm: a function from an agent's complete local
observation history to a degree-valid action. -/
structure Algorithm where
  /-- Deterministic decision rule mapping the local observation history `[obs₀, …, obsₜ]` to the
  action taken in round `t + 1`. -/
  step : List Obs → Action
  /-- Any chosen port is strictly smaller than the degree of the currently occupied node. -/
  step_valid :
    ∀ (h : List Obs) (o : Obs), h.getLast? = some o → ∀ p, step h = .move p → p < o.degree

namespace Algorithm

/-- Construct an `Algorithm` from a local deterministic state machine `(init, next)` whose
emitted moves respect the currently observed degree. -/
def ofMachine {S : Type*}
    (init : Obs → S × Action)
    (next : S → Obs → S × Action)
    (hinit : ∀ o p, (init o).2 = .move p → p < o.degree)
    (hnext : ∀ s o p, (next s o).2 = .move p → p < o.degree) : Algorithm where
  step h :=
    match h with
    | [] => .stay
    | o₀ :: rest => (rest.foldl (fun sa o' ↦ next sa.1 o') (init o₀)).2
  step_valid h o hlast p hp := by
    cases h with
    | nil => simp at hlast
    | cons o₀ rest =>
        cases hr : rest.reverse with
        | nil =>
            have hrest : rest = [] := List.reverse_eq_nil_iff.1 hr
            subst hrest
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact hinit o₀ p hp
        | cons last prevRev =>
            have hrest : rest = prevRev.reverse ++ [last] := by
              have := congrArg List.reverse hr
              simpa using this
            rw [hrest] at hlast hp
            have hlast' : last = o := by
              have hcons : (o₀ :: (prevRev.reverse ++ [last])) =
                  (o₀ :: prevRev.reverse) ++ [last] := rfl
              rw [hcons, List.getLast?_concat] at hlast
              exact Option.some.inj hlast
            subst hlast'
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
            exact hnext _ last p hp

/-- Folding state of `Algorithm.ofMachine` over a nonempty history `o₀ :: rest`. -/
def ofMachineState {S : Type*}
    (init : Obs → S × Action) (next : S → Obs → S × Action) : List Obs → Option (S × Action)
  | [] => none
  | o :: rest => some (rest.foldl (fun sa o' ↦ next sa.1 o') (init o))

/-- `ofMachineState` on a singleton history returns `some (init o)`. -/
@[simp]
theorem ofMachineState_singleton {S : Type*}
    (init : Obs → S × Action) (next : S → Obs → S × Action) (o : Obs) :
    ofMachineState init next [o] = some (init o) := by
  simp [ofMachineState]

/-- The action returned by `Algorithm.ofMachine` matches `ofMachineState`. -/
theorem ofMachine_step_eq {S : Type*}
    (init : Obs → S × Action) (next : S → Obs → S × Action)
    (hinit : ∀ o p, (init o).2 = .move p → p < o.degree)
    (hnext : ∀ s o p, (next s o).2 = .move p → p < o.degree)
    {h : List Obs} {sa : S × Action}
    (hs : ofMachineState init next h = some sa) :
    (ofMachine init next hinit hnext).step h = sa.2 := by
  cases h with
  | nil => simp [ofMachineState] at hs
  | cons o rest =>
      simp only [ofMachineState, Option.some.injEq] at hs
      simp [ofMachine, hs]

/-- Appending one observation advances `ofMachineState` by one call to `next`. -/
theorem ofMachineState_append {S : Type*}
    (init : Obs → S × Action) (next : S → Obs → S × Action)
    {h : List Obs} {sa : S × Action} (o' : Obs)
    (hs : ofMachineState init next h = some sa) :
    ofMachineState init next (h ++ [o']) = some (next sa.1 o') := by
  cases h with
  | nil => simp [ofMachineState] at hs
  | cons o rest =>
      simp only [ofMachineState, Option.some.injEq] at hs
      simp [ofMachineState, List.foldl_append, hs]

end Algorithm

/-- Joint synchronous execution state of two anonymous agents in the footprint model. -/
structure ExecState (V : Type*) where
  /-- Current vertex of agent `A`. -/
  posA : V
  /-- Current vertex of agent `B`. -/
  posB : V
  /-- Observation history of agent `A` (`[obs₀, …, obsₜ]`). -/
  histA : List Obs
  /-- Observation history of agent `B` (`[obs₀, …, obsₜ]`). -/
  histB : List Obs
  /-- Set of vertices permanently marked with a footprint after round `t`. -/
  marked : Set V

/-- Single-agent position and observation update in one synchronous round. -/
noncomputable def execMoveOne {V : Type*} (G : PortGraph V) (marked : Set V)
    (pos : V) (act : Action) : V × Obs := by
  classical
  exact match act with
    | .stay => (pos, ⟨G.deg pos, none, decide (pos ∈ marked)⟩)
    | .move p =>
        if hp : p < G.deg pos then
          let nxt := G.neighbor pos ⟨p, hp⟩
          let q := G.enterPort pos ⟨p, hp⟩
          (nxt, ⟨G.deg nxt, some q.val, decide (nxt ∈ marked)⟩)
        else
          (pos, ⟨G.deg pos, none, decide (pos ∈ marked)⟩)

/-- `execMoveOne` for `.stay` keeps the agent at `pos`. -/
@[simp]
theorem execMoveOne_stay {V : Type*} (G : PortGraph V) (marked : Set V) (pos : V) :
    (execMoveOne G marked pos .stay).1 = pos := by
  unfold execMoveOne
  simp

/-- Observation produced by `execMoveOne` on `.stay`. -/
theorem execMoveOne_stay_obs {V : Type*} (G : PortGraph V) (marked : Set V) (pos : V) :
    (execMoveOne G marked pos .stay).2.degree = G.deg pos ∧
    (execMoveOne G marked pos .stay).2.inPort = none ∧
    ((execMoveOne G marked pos .stay).2.wasMarked = true ↔ pos ∈ marked) := by
  classical
  unfold execMoveOne
  simp

/-- `execMoveOne` for a valid `.move p` moves to `G.neighbor pos ⟨p, hp⟩`. -/
theorem execMoveOne_move {V : Type*} (G : PortGraph V) (marked : Set V) (pos : V)
    {p : ℕ} (hp : p < G.deg pos) :
    (execMoveOne G marked pos (.move p)).1 = G.neighbor pos ⟨p, hp⟩ ∧
    (execMoveOne G marked pos (.move p)).2.degree = G.deg (G.neighbor pos ⟨p, hp⟩) ∧
    (execMoveOne G marked pos (.move p)).2.inPort = some (G.enterPort pos ⟨p, hp⟩).val ∧
    ((execMoveOne G marked pos (.move p)).2.wasMarked = true ↔
      G.neighbor pos ⟨p, hp⟩ ∈ marked) := by
  classical
  unfold execMoveOne
  simp [hp]

/-- The observed degree returned by `execMoveOne` always equals the degree of the new vertex. -/
theorem execMoveOne_degree {V : Type*} (G : PortGraph V) (marked : Set V) (pos : V)
    (act : Action) :
    (execMoveOne G marked pos act).2.degree = G.deg (execMoveOne G marked pos act).1 := by
  classical
  unfold execMoveOne
  cases act with
  | stay => rfl
  | move p =>
      dsimp only
      split_ifs with hp <;> rfl

/-- Initial state at round `0`: agents start at `baseA` and `baseB`, both unmarked upon arrival,
and leave footprints on `{baseA, baseB}`. -/
def execInit {V : Type*} (inst : Instance V) : ExecState V where
  posA := inst.baseA
  posB := inst.baseB
  histA := [⟨inst.graph.deg inst.baseA, none, false⟩]
  histB := [⟨inst.graph.deg inst.baseB, none, false⟩]
  marked := {inst.baseA, inst.baseB}

/-- Initial state projections. -/
@[simp]
theorem execInit_posA {V : Type*} (inst : Instance V) : (execInit inst).posA = inst.baseA := by
  simp [execInit]

/-- Initial position of agent `B`. -/
@[simp]
theorem execInit_posB {V : Type*} (inst : Instance V) : (execInit inst).posB = inst.baseB := by
  simp [execInit]

/-- Initial observation history of agent `A`. -/
@[simp]
theorem execInit_histA {V : Type*} (inst : Instance V) :
    (execInit inst).histA = [⟨inst.graph.deg inst.baseA, none, false⟩] := by
  simp [execInit]

/-- Initial observation history of agent `B`. -/
@[simp]
theorem execInit_histB {V : Type*} (inst : Instance V) :
    (execInit inst).histB = [⟨inst.graph.deg inst.baseB, none, false⟩] := by
  simp [execInit]

/-- Initial marked set `{baseA, baseB}`. -/
@[simp]
theorem execInit_marked {V : Type*} (inst : Instance V) :
    (execInit inst).marked = {inst.baseA, inst.baseB} := by
  simp [execInit]

/-- Advance the synchronous execution by one round under algorithm `alg`. -/
noncomputable def execStep {V : Type*} (G : PortGraph V) (alg : Algorithm)
    (st : ExecState V) : ExecState V :=
  let resA := execMoveOne G st.marked st.posA (alg.step st.histA)
  let resB := execMoveOne G st.marked st.posB (alg.step st.histB)
  { posA := resA.1
    posB := resB.1
    histA := st.histA ++ [resA.2]
    histB := st.histB ++ [resB.2]
    marked := st.marked ∪ {resA.1, resB.1} }

/-- Position of agent `A` after one `execStep`. -/
@[simp]
theorem execStep_posA {V : Type*} (G : PortGraph V) (alg : Algorithm) (st : ExecState V) :
    (execStep G alg st).posA = (execMoveOne G st.marked st.posA (alg.step st.histA)).1 := by
  simp [execStep]

/-- Position of agent `B` after one `execStep`. -/
@[simp]
theorem execStep_posB {V : Type*} (G : PortGraph V) (alg : Algorithm) (st : ExecState V) :
    (execStep G alg st).posB = (execMoveOne G st.marked st.posB (alg.step st.histB)).1 := by
  simp [execStep]

/-- Observation history of agent `A` after one `execStep`. -/
@[simp]
theorem execStep_histA {V : Type*} (G : PortGraph V) (alg : Algorithm) (st : ExecState V) :
    (execStep G alg st).histA =
      st.histA ++ [(execMoveOne G st.marked st.posA (alg.step st.histA)).2] := by
  simp [execStep]

/-- Observation history of agent `B` after one `execStep`. -/
@[simp]
theorem execStep_histB {V : Type*} (G : PortGraph V) (alg : Algorithm) (st : ExecState V) :
    (execStep G alg st).histB =
      st.histB ++ [(execMoveOne G st.marked st.posB (alg.step st.histB)).2] := by
  simp [execStep]

/-- Marked set after one `execStep`. -/
@[simp]
theorem execStep_marked {V : Type*} (G : PortGraph V) (alg : Algorithm) (st : ExecState V) :
    (execStep G alg st).marked =
      st.marked ∪ {(execMoveOne G st.marked st.posA (alg.step st.histA)).1,
        (execMoveOne G st.marked st.posB (alg.step st.histB)).1} := by
  simp [execStep]

namespace Instance

variable {V : Type*}

/-- State of the synchronous execution of `alg` on `inst` after `t` rounds. -/
noncomputable def runState (inst : Instance V) (alg : Algorithm) : ℕ → ExecState V
  | 0 => execInit inst
  | t + 1 => execStep inst.graph alg (runState inst alg t)

/-- At round `0`, `runState` is `execInit`. -/
@[simp]
theorem runState_zero (inst : Instance V) (alg : Algorithm) :
    inst.runState alg 0 = execInit inst := by
  simp [runState]

/-- Round `t + 1` applies `execStep` to round `t`. -/
@[simp]
theorem runState_succ (inst : Instance V) (alg : Algorithm) (t : ℕ) :
    inst.runState alg (t + 1) = execStep inst.graph alg (inst.runState alg t) := by
  rw [runState]

/-- At every round `t`, both current positions belong to `marked`, and the last observation in
each history records the current node's degree. -/
theorem runState_invariants (inst : Instance V) (alg : Algorithm) (t : ℕ) :
    (inst.runState alg t).posA ∈ (inst.runState alg t).marked ∧
    (inst.runState alg t).posB ∈ (inst.runState alg t).marked ∧
    (∃ oA, (inst.runState alg t).histA.getLast? = some oA ∧
      oA.degree = inst.graph.deg (inst.runState alg t).posA) ∧
    (∃ oB, (inst.runState alg t).histB.getLast? = some oB ∧
      oB.degree = inst.graph.deg (inst.runState alg t).posB) := by
  induction t with
  | zero =>
      simp only [runState_zero, execInit]
      refine ⟨Or.inl rfl, Or.inr rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  | succ t _ =>
      simp only [runState_succ, execStep]
      refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_, ?_⟩
      · refine ⟨_, List.getLast?_concat, ?_⟩
        exact execMoveOne_degree inst.graph _ _ _
      · refine ⟨_, List.getLast?_concat, ?_⟩
        exact execMoveOne_degree inst.graph _ _ _

/-- Every move chosen by `alg` on agent `A` is strictly below the current node's degree. -/
theorem step_valid_A (inst : Instance V) (alg : Algorithm) (t : ℕ) {p : ℕ}
    (hp : alg.step (inst.runState alg t).histA = .move p) :
    p < inst.graph.deg (inst.runState alg t).posA := by
  rcases (inst.runState_invariants alg t).2.2.1 with ⟨oA, hlast, hdeg⟩
  rw [← hdeg]
  exact alg.step_valid _ oA hlast p hp

/-- Every move chosen by `alg` on agent `B` is strictly below the current node's degree. -/
theorem step_valid_B (inst : Instance V) (alg : Algorithm) (t : ℕ) {p : ℕ}
    (hp : alg.step (inst.runState alg t).histB = .move p) :
    p < inst.graph.deg (inst.runState alg t).posB := by
  rcases (inst.runState_invariants alg t).2.2.2 with ⟨oB, hlast, hdeg⟩
  rw [← hdeg]
  exact alg.step_valid _ oB hlast p hp

/-- The marked set is monotone with respect to rounds. -/
theorem marked_mono (inst : Instance V) (alg : Algorithm) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (inst.runState alg t₁).marked ⊆ (inst.runState alg t₂).marked := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
      refine ih.trans ?_
      rw [runState_succ]
      exact Set.subset_union_left

/-- Algorithm `alg` achieves rendezvous on `inst` iff there is a round `t` where both agents occupy
the same vertex. -/
def AchievesRendezvous (inst : Instance V) (alg : Algorithm) : Prop :=
  ∃ t : ℕ, (inst.runState alg t).posA = (inst.runState alg t).posB

/-- Characterization of `AchievesRendezvous`. -/
theorem achievesRendezvous_iff (inst : Instance V) (alg : Algorithm) :
    inst.AchievesRendezvous alg ↔
      ∃ t : ℕ, (inst.runState alg t).posA = (inst.runState alg t).posB :=
  Iff.rfl

/-- Instance `inst` is feasible iff some deterministic anonymous algorithm achieves rendezvous on
it. -/
def Feasible (inst : Instance V) : Prop :=
  ∃ alg : Algorithm, inst.AchievesRendezvous alg

/-- Characterization of `Feasible`. -/
theorem feasible_iff (inst : Instance V) :
    inst.Feasible ↔ ∃ alg : Algorithm, inst.AchievesRendezvous alg :=
  Iff.rfl

end Instance

/-- An algorithm `alg` is universal (for all finite or countably infinite connected instances in
universe `u`) iff it achieves rendezvous on every feasible instance. -/
def IsUniversal.{u} (alg : Algorithm) : Prop :=
  ∀ (V : Type u) (inst : Instance V), inst.Feasible → inst.AchievesRendezvous alg

/-- Characterization of `IsUniversal`. -/
theorem isUniversal_iff.{u} (alg : Algorithm) :
    IsUniversal.{u} alg ↔
      ∀ (V : Type u) (inst : Instance V), inst.Feasible → inst.AchievesRendezvous alg :=
  Iff.rfl

/-! ### Parallel run and Proposition 2.1 -/

namespace PortGraph

variable {V : Type*} (G : PortGraph V)

/-- The `i`-th node (`0 ≤ i ≤ π.length`) along path `π` starting at `v` (returning `v` if `π.take i`
is invalid). -/
def pathNodeAt (v : V) (π : PortPath) (i : ℕ) : V :=
  (G.followPath v (π.take i)).getD v

/-- At step `0`, `pathNodeAt` is the starting vertex `v`. -/
@[simp]
theorem pathNodeAt_zero (v : V) (π : PortPath) : G.pathNodeAt v π 0 = v := by
  simp [pathNodeAt]

/-- If `followPath v (π.take i) = some w`, then `pathNodeAt v π i = w`. -/
theorem pathNodeAt_of_followPath {v w : V} {π : PortPath} {i : ℕ}
    (h : G.followPath v (π.take i) = some w) : G.pathNodeAt v π i = w := by
  simp [pathNodeAt, h]

/-- Stepping along a valid first edge shifts `pathNodeAt` by `1`. -/
theorem pathNodeAt_cons_succ (v : V) (p : Fin (G.deg v)) (rest : PortPath) (k : ℕ)
    (hval : G.IsValidPath (G.neighbor v p) (rest.take k)) :
    G.pathNodeAt v ((p.val, (G.enterPort v p).val) :: rest) (k + 1) =
      G.pathNodeAt (G.neighbor v p) rest k := by
  obtain ⟨w, hw⟩ := (G.isValidPath_iff_exists _ _).1 hval
  rw [G.pathNodeAt_of_followPath hw]
  apply G.pathNodeAt_of_followPath
  simp only [List.take_succ_cons]
  rw [G.followPath_cons]
  simp only [p.isLt, ↓reduceDIte, ↓reduceIte]
  exact hw

/-- If `followPath v π = some w`, then `pathNodeAt v π π.length = w`. -/
theorem pathNodeAt_length {v w : V} {π : PortPath} (h : G.followPath v π = some w) :
    G.pathNodeAt v π π.length = w := by
  simp [pathNodeAt, h]

/-- For `j ≤ π.length`, `pathNodeAt` on `π ++ σ` agrees with `pathNodeAt` on `π`. -/
theorem pathNodeAt_append_left (v : V) (π σ : PortPath) {j : ℕ} (hj : j ≤ π.length) :
    G.pathNodeAt v (π ++ σ) j = G.pathNodeAt v π j := by
  simp [pathNodeAt, List.take_append_of_le_length hj]

/-- The set of nodes already marked before round `i` in the parallel run `[G, u, v, π]`. -/
def parallelMarkedBefore (u v : V) (π : PortPath) (i : ℕ) : Set V :=
  { w | ∃ j < i, w = G.pathNodeAt u π j ∨ w = G.pathNodeAt v π j }

/-- Footprint status (`true` = 1, `false` = 0) of node `uᵢ` at step `i` in the parallel run
`[G, u, v, π]`. -/
noncomputable def footprintStatusA (u v : V) (π : PortPath) (i : ℕ) : Bool := by
  classical
  exact decide (G.pathNodeAt u π i ∈ G.parallelMarkedBefore u v π i)

/-- Footprint status (`true` = 1, `false` = 0) of node `vᵢ` at step `i` in the parallel run
`[G, u, v, π]`. -/
noncomputable def footprintStatusB (u v : V) (π : PortPath) (i : ℕ) : Bool := by
  classical
  exact decide (G.pathNodeAt v π i ∈ G.parallelMarkedBefore u v π i)

end PortGraph

/-- Helper invariant for synchronized prefixes of an execution from symmetric bases: if histories
agree through round `r`, there exists a shared path `π` matching both positions and the exact set
of marked nodes. -/
private theorem sync_prefix_path {V : Type*} (inst : Instance V) (alg : Algorithm)
    (hsym : inst.graph.Symmetric inst.baseA inst.baseB) (r : ℕ)
    (heq : ∀ s < r, (inst.runState alg s).histA = (inst.runState alg s).histB) :
    ∃ π : PortPath,
      inst.graph.followPath inst.baseA π = some (inst.runState alg r).posA ∧
      inst.graph.followPath inst.baseB π = some (inst.runState alg r).posB ∧
      (inst.runState alg r).marked =
        inst.graph.parallelMarkedBefore inst.baseA inst.baseB π (π.length + 1) := by
  induction r with
  | zero =>
      refine ⟨[], inst.graph.followPath_nil _, inst.graph.followPath_nil _, ?_⟩
      ext w
      simp [execInit, PortGraph.parallelMarkedBefore]
  | succ r ih =>
      rcases ih (fun s hs ↦ heq s (Nat.lt_succ_of_lt hs)) with ⟨π, hA, hB, hM⟩
      have hr : (inst.runState alg r).histA = (inst.runState alg r).histB :=
        heq r (Nat.lt_succ_self r)
      have hsym_r : inst.graph.Symmetric (inst.runState alg r).posA (inst.runState alg r).posB :=
        inst.graph.symmetric_of_followPath hsym hA hB
      have hdeg_r : inst.graph.deg (inst.runState alg r).posA =
          inst.graph.deg (inst.runState alg r).posB :=
        inst.graph.deg_eq_of_symmetric hsym_r
      cases hact : alg.step (inst.runState alg r).histA with
      | stay =>
          have hactB : alg.step (inst.runState alg r).histB = .stay := by rw [← hr, hact]
          refine ⟨π, ?_, ?_, ?_⟩
          · simp [execStep, hact, hA]
          · simp [execStep, hactB, hB]
          · simp only [Instance.runState_succ, execStep, hact, hactB, execMoveOne_stay]
            rw [← hM]
            have hinv := inst.runState_invariants alg r
            ext w
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (hw | rfl | rfl)
              · exact hw
              · exact hinv.1
              · exact hinv.2.1
            · exact Or.inl
      | move p =>
          have hactB : alg.step (inst.runState alg r).histB = .move p := by rw [← hr, hact]
          have hpA : p < inst.graph.deg (inst.runState alg r).posA := inst.step_valid_A alg r hact
          have hpB : p < inst.graph.deg (inst.runState alg r).posB := by rw [← hdeg_r]; exact hpA
          have hq : (inst.graph.enterPort (inst.runState alg r).posA ⟨p, hpA⟩).val =
              (inst.graph.enterPort (inst.runState alg r).posB ⟨p, hpB⟩).val :=
            inst.graph.enterPort_eq_of_symmetric hsym_r p hpA hpB
          let q := (inst.graph.enterPort (inst.runState alg r).posA ⟨p, hpA⟩).val
          let π' := π ++ [(p, q)]
          have hposA' : (inst.runState alg (r + 1)).posA =
              inst.graph.neighbor (inst.runState alg r).posA ⟨p, hpA⟩ := by
            simp only [Instance.runState_succ, execStep, hact]
            exact (execMoveOne_move inst.graph _ _ hpA).1
          have hposB' : (inst.runState alg (r + 1)).posB =
              inst.graph.neighbor (inst.runState alg r).posB ⟨p, hpB⟩ := by
            simp only [Instance.runState_succ, execStep, hactB]
            exact (execMoveOne_move inst.graph _ _ hpB).1
          have hA' :
              inst.graph.followPath inst.baseA π' = some (inst.runState alg (r + 1)).posA := by
            rw [hposA', PortGraph.followPath_append, hA]
            simp only [Option.bind_some]
            rw [PortGraph.followPath_cons]
            simp [hpA, q]
          have hB' :
              inst.graph.followPath inst.baseB π' = some (inst.runState alg (r + 1)).posB := by
            rw [hposB', PortGraph.followPath_append, hB]
            simp only [Option.bind_some]
            rw [PortGraph.followPath_cons]
            simp [hpB, q, hq.symm]
          refine ⟨π', hA', hB', ?_⟩
          have hlen' : π'.length = π.length + 1 := by simp [π']
          ext w
          simp only [Instance.runState_succ, execStep, hact, hactB, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff,
            (execMoveOne_move inst.graph _ _ hpA).1, (execMoveOne_move inst.graph _ _ hpB).1,
            hM, PortGraph.parallelMarkedBefore, Set.mem_ofPred_eq, hlen']
          constructor
          · rintro (⟨j, hj, hjw⟩ | rfl | rfl)
            · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
              have hjle : j ≤ π.length := Nat.lt_succ_iff.1 hj
              rw [inst.graph.pathNodeAt_append_left inst.baseA π [(p, q)] hjle,
                inst.graph.pathNodeAt_append_left inst.baseB π [(p, q)] hjle]
              exact hjw
            · refine ⟨π.length + 1, Nat.lt_succ_self _, Or.inl ?_⟩
              rw [← hlen', inst.graph.pathNodeAt_length hA', hposA']
            · refine ⟨π.length + 1, Nat.lt_succ_self _, Or.inr ?_⟩
              rw [← hlen', inst.graph.pathNodeAt_length hB', hposB']
          · rintro ⟨j, hj, hjw⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
            · left
              refine ⟨j, hlt, ?_⟩
              have hjle : j ≤ π.length := Nat.lt_succ_iff.1 hlt
              rw [inst.graph.pathNodeAt_append_left inst.baseA π [(p, q)] hjle,
                inst.graph.pathNodeAt_append_left inst.baseB π [(p, q)] hjle] at hjw
              exact hjw
            · rw [← hlen', inst.graph.pathNodeAt_length hA', hposA',
                inst.graph.pathNodeAt_length hB', hposB'] at hjw
              exact Or.inr hjw

/-- **Proposition 2.1** (`\label{condition}`, `main.tex:143-152`):
If the instance `(G, u, v)` is feasible in the model with footprints, then either `u` and `v` are
non-symmetric, or `u` and `v` are symmetric and there exists a valid path `π` of length `k` in `G`
and an index `1 ≤ i ≤ k` such that the footprint statuses of `uᵢ` and `vᵢ` in the parallel run
`[G, u, v, π]` differ. -/
theorem proposition_condition {V : Type*} (inst : Instance V) (hfeas : inst.Feasible) :
    ¬ inst.graph.Symmetric inst.baseA inst.baseB ∨
    (inst.graph.Symmetric inst.baseA inst.baseB ∧
      ∃ (π : PortPath) (i : ℕ),
        inst.graph.IsValidPath inst.baseA π ∧
        inst.graph.IsValidPath inst.baseB π ∧
        1 ≤ i ∧ i ≤ π.length ∧
        inst.graph.footprintStatusA inst.baseA inst.baseB π i ≠
          inst.graph.footprintStatusB inst.baseA inst.baseB π i) := by
  classical
  by_cases hsym : inst.graph.Symmetric inst.baseA inst.baseB
  · right
    refine ⟨hsym, ?_⟩
    rcases hfeas with ⟨alg, T, hmeet⟩
    have hdiff : ∃ t : ℕ, (inst.runState alg t).histA ≠ (inst.runState alg t).histB := by
      by_contra hall
      push Not at hall
      rcases sync_prefix_path inst alg hsym T (fun s _ ↦ hall s) with ⟨π, hA, hB, _⟩
      rw [hmeet] at hA
      exact inst.base_ne (inst.graph.eq_of_followPath_eq hA hB)
    let t := Nat.find hdiff
    have ht_ne : (inst.runState alg t).histA ≠ (inst.runState alg t).histB := Nat.find_spec hdiff
    have ht_min : ∀ s < t, (inst.runState alg s).histA = (inst.runState alg s).histB := by
      intro s hs
      by_contra hne
      exact Nat.find_min hdiff hs hne
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · exfalso
        apply ht_ne
        rw [h0]
        simp [execInit, inst.graph.deg_eq_of_symmetric hsym]
      · exact hpos
    obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
    rw [hr_eq] at ht_ne ht_min
    rcases sync_prefix_path inst alg hsym r (fun s hs ↦ ht_min s (Nat.lt_succ_of_lt hs)) with
      ⟨π, hA, hB, hM⟩
    have hr : (inst.runState alg r).histA = (inst.runState alg r).histB :=
      ht_min r (Nat.lt_succ_self r)
    have hsym_r : inst.graph.Symmetric (inst.runState alg r).posA (inst.runState alg r).posB :=
      inst.graph.symmetric_of_followPath hsym hA hB
    have hdeg_r : inst.graph.deg (inst.runState alg r).posA =
        inst.graph.deg (inst.runState alg r).posB :=
      inst.graph.deg_eq_of_symmetric hsym_r
    cases hact : alg.step (inst.runState alg r).histA with
    | stay =>
        exfalso
        apply ht_ne
        have hactB : alg.step (inst.runState alg r).histB = .stay := by rw [← hr, hact]
        have hinv := inst.runState_invariants alg r
        simp only [Instance.runState_succ, execStep, hact, hactB]
        rw [hr]
        congr 1
        unfold execMoveOne
        simp [hdeg_r, hinv.1, hinv.2.1]
    | move p =>
        have hactB : alg.step (inst.runState alg r).histB = .move p := by rw [← hr, hact]
        have hpA : p < inst.graph.deg (inst.runState alg r).posA := inst.step_valid_A alg r hact
        have hpB : p < inst.graph.deg (inst.runState alg r).posB := by rw [← hdeg_r]; exact hpA
        have hq : (inst.graph.enterPort (inst.runState alg r).posA ⟨p, hpA⟩).val =
            (inst.graph.enterPort (inst.runState alg r).posB ⟨p, hpB⟩).val :=
          inst.graph.enterPort_eq_of_symmetric hsym_r p hpA hpB
        let q := (inst.graph.enterPort (inst.runState alg r).posA ⟨p, hpA⟩).val
        let π' := π ++ [(p, q)]
        have hA' : inst.graph.followPath inst.baseA π' =
            some (inst.graph.neighbor (inst.runState alg r).posA ⟨p, hpA⟩) := by
          rw [PortGraph.followPath_append, hA]
          simp only [Option.bind_some]
          rw [PortGraph.followPath_cons]
          simp [hpA, q]
        have hB' : inst.graph.followPath inst.baseB π' =
            some (inst.graph.neighbor (inst.runState alg r).posB ⟨p, hpB⟩) := by
          rw [PortGraph.followPath_append, hB]
          simp only [Option.bind_some]
          rw [PortGraph.followPath_cons]
          simp [hpB, q, hq.symm]
        have hsym' : inst.graph.Symmetric
            (inst.graph.neighbor (inst.runState alg r).posA ⟨p, hpA⟩)
            (inst.graph.neighbor (inst.runState alg r).posB ⟨p, hpB⟩) :=
          inst.graph.symmetric_of_followPath hsym hA' hB'
        have hdeg' : inst.graph.deg (inst.graph.neighbor (inst.runState alg r).posA ⟨p, hpA⟩) =
            inst.graph.deg (inst.graph.neighbor (inst.runState alg r).posB ⟨p, hpB⟩) :=
          inst.graph.deg_eq_of_symmetric hsym'
        have hlen' : π'.length = π.length + 1 := by simp [π']
        refine ⟨π', π'.length, (inst.graph.isValidPath_iff_exists _ _).2 ⟨_, hA'⟩,
          (inst.graph.isValidPath_iff_exists _ _).2 ⟨_, hB'⟩,
          by omega, le_rfl, ?_⟩
        intro hfs
        apply ht_ne
        simp only [Instance.runState_succ, execStep, hact, hactB]
        rw [hr]
        congr 1
        have hmA := execMoveOne_move inst.graph (inst.runState alg r).marked
          (inst.runState alg r).posA hpA
        have hmB := execMoveOne_move inst.graph (inst.runState alg r).marked
          (inst.runState alg r).posB hpB
        have hpm : (inst.runState alg r).marked =
            inst.graph.parallelMarkedBefore inst.baseA inst.baseB π' π'.length := by
          rw [hM, hlen']
          ext w
          simp only [PortGraph.parallelMarkedBefore, Set.mem_ofPred_eq]
          constructor <;> rintro ⟨j, hj, hjw⟩ <;> refine ⟨j, hj, ?_⟩
          · have hjle : j ≤ π.length := Nat.lt_succ_iff.1 hj
            rwa [inst.graph.pathNodeAt_append_left inst.baseA π [(p, q)] hjle,
              inst.graph.pathNodeAt_append_left inst.baseB π [(p, q)] hjle]
          · have hjle : j ≤ π.length := Nat.lt_succ_iff.1 hj
            rwa [inst.graph.pathNodeAt_append_left inst.baseA π [(p, q)] hjle,
              inst.graph.pathNodeAt_append_left inst.baseB π [(p, q)] hjle] at hjw
        have hwm : (execMoveOne inst.graph (inst.runState alg r).marked
              (inst.runState alg r).posA (.move p)).2.wasMarked =
            (execMoveOne inst.graph (inst.runState alg r).marked
              (inst.runState alg r).posB (.move p)).2.wasMarked := by
          apply Bool.eq_iff_iff.2
          rw [hmA.2.2.2, hmB.2.2.2, hpm, ← inst.graph.pathNodeAt_length hA',
            ← inst.graph.pathNodeAt_length hB']
          have hfs' : decide (inst.graph.pathNodeAt inst.baseA π' π'.length ∈
                inst.graph.parallelMarkedBefore inst.baseA inst.baseB π' π'.length) =
              decide (inst.graph.pathNodeAt inst.baseB π' π'.length ∈
                inst.graph.parallelMarkedBefore inst.baseA inst.baseB π' π'.length) := by
            simpa [PortGraph.footprintStatusA, PortGraph.footprintStatusB] using hfs
          simpa using congrArg (· = true) hfs'
        apply congrArg (fun x ↦ [x])
        exact Obs.ext (hmA.2.1.trans (hdeg'.trans hmB.2.1.symm))
          (hmA.2.2.1.trans ((congrArg some hq).trans hmB.2.2.1.symm)) hwm
  · exact Or.inl hsym

end Papers.arxiv_2608_08981
