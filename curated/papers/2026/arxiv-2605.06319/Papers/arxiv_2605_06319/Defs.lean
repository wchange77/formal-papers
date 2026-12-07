module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen, "Designing
   Capacitated Subnetworks for Shortest Path Routing", arXiv:2605.06319,
   https://arxiv.org/abs/2605.06319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Flow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacitated Networks, Simple Paths, and Routing Models (`arXiv:2605.06319`)

Core mathematical objects for Chimani and Ilsen, *Designing Capacitated Subnetworks for Shortest
Path Routing* (`arXiv:2605.06319`, Sections 1–3).

## Main definitions

* `Papers.arxiv_2605_06319.CapacitatedNetwork`: a directed graph `G = (V, A)` equipped with
  positive per-connection capacities `ccap`, positive arc lengths `len`, and positive connection
  multiplicities `mult` (`λ`).
* `Papers.arxiv_2605_06319.SimplePath`: a simple directed `s`–`t` path (`TauCeti.ArrowWalk` with
  `IsPath`), with arc count, metric length, single-arc constructor, and unique prefix/suffix
  subpath decomposition `prefixSubpath` / `suffixSubpath`.
* `Papers.arxiv_2605_06319.PathOrder`: strict total order `≺` on `SimplePath` compatible with
  metric lengths, together with `IsSubpathConsistent` and `IsOneShortest`.
* `Papers.arxiv_2605_06319.CapacitatedNetwork.IsSPRRoutable`,
  `Papers.arxiv_2605_06319.CapacitatedNetwork.IsFSPNDFeasible`,
  `Papers.arxiv_2605_06319.CapacitatedNetwork.IsMCFRoutable`,
  `Papers.arxiv_2605_06319.CapacitatedNetwork.IsTOCAFeasible`:
  shortest-path routing (SPR), fixed-shortest-path network design (F-SPND), multi-commodity flow
  (MCF), and traffic-oblivious cable activation (TOCA).
* `Papers.arxiv_2605_06319.CapacitatedNetwork.linkUtilization`: link utilization of an active arc.

## Main results

* `Papers.arxiv_2605_06319.SimplePath.prefixSubpath_comp_suffixSubpath`: canonical splitting of a
  simple path at any visited vertex into prefix and suffix subpaths.
* `Papers.arxiv_2605_06319.CapacitatedNetwork.shortest_prefix_of_subpathConsistent` and
  `Papers.arxiv_2605_06319.CapacitatedNetwork.shortest_suffix_of_subpathConsistent`: optimal
  substructure of shortest active paths under subpath-consistent tie-breaking.
* `Papers.arxiv_2605_06319.CapacitatedNetwork.isMCFRoutable_of_isSPRRoutable`: SPR-routability
  implies MCF-routability.
* `Papers.arxiv_2605_06319.CapacitatedNetwork.isSPRRoutable_of_linkUtilization_le_one`:
  maximum link utilization at most `1` guarantees SPR-routability.
-/

public section

namespace Papers.arxiv_2605_06319

open TauCeti

/-! ### Capacitated Networks -/

/-- A capacitated directed network `(G, ccap, len, λ)` with positive per-connection capacities,
positive arc lengths, and positive connection multiplicities per arc (`main.tex:241-243`). -/
@[ext]
structure CapacitatedNetwork (V : Type*) where
  /-- Underlying directed graph `G = (V, A)`. -/
  graph : Digraph V
  /-- Capacity `ccap(a) ∈ ℕ≥1` of a single connection along arc `a`. -/
  ccap : Assignment graph.AdjHom ℕ
  /-- Every connection has positive capacity. -/
  ccap_pos : ∀ ⦃u v : V⦄ (e : graph.AdjHom u v), 0 < ccap e
  /-- Length (IGP weight) `len(a) ∈ ℕ≥1` of arc `a`. -/
  len : Assignment graph.AdjHom ℕ
  /-- Every arc has positive length. -/
  len_pos : ∀ ⦃u v : V⦄ (e : graph.AdjHom u v), 0 < len e
  /-- Available number of connections `λ_a ∈ ℕ≥1` along arc `a`. -/
  mult : Assignment graph.AdjHom ℕ
  /-- Every arc has at least one available connection. -/
  mult_pos : ∀ ⦃u v : V⦄ (e : graph.AdjHom u v), 0 < mult e

/-- An arc of a digraph `G`, recorded with its endpoints `(u, v)` and adjacency witness. -/
abbrev Arc {V : Type*} (G : Digraph V) := Σ u v : V, G.AdjHom u v

/-- A traffic demand matrix `T : V × V → ℕ` (`main.tex:245`). -/
abbrev TrafficMatrix (V : Type*) := V → V → ℕ

namespace CapacitatedNetwork

variable {V : Type*} (N : CapacitatedNetwork V)

/-- Full link capacity `fcap(a) := λ_a · ccap(a)` when all connections are active
(`main.tex:243`). -/
def fcap : Assignment N.graph.AdjHom ℕ :=
  fun _ _ e ↦ N.mult e * N.ccap e

/-- Evaluation of `fcap` on an arc. -/
theorem fcap_eq ⦃u v : V⦄ (e : N.graph.AdjHom u v) : N.fcap e = N.mult e * N.ccap e := by
  rfl

/-- Every arc has positive full link capacity. -/
theorem fcap_pos ⦃u v : V⦄ (e : N.graph.AdjHom u v) : 0 < N.fcap e :=
  Nat.mul_pos (N.mult_pos e) (N.ccap_pos e)

/-- Real-valued full link capacity assignment. -/
def fcapReal : Assignment N.graph.AdjHom ℝ :=
  fun _ _ e ↦ (N.fcap e : ℝ)

/-- Evaluation of `fcapReal` on an arc. -/
theorem fcapReal_eq ⦃u v : V⦄ (e : N.graph.AdjHom u v) : N.fcapReal e = (N.fcap e : ℝ) := by
  rfl

/-- Real-valued full link capacity is nonnegative. -/
theorem fcapReal_nonneg : (0 : Assignment N.graph.AdjHom ℝ) ≤ N.fcapReal :=
  fun _ _ e ↦ Nat.cast_nonneg (N.fcap e)

/-- Real-valued effective arc capacity `ecap(a) := ccap(a) · x_a` induced by a (possibly
fractional) connection vector `x` (`main.tex:330-332`). -/
def ecapReal (x : Assignment N.graph.AdjHom ℝ) : Assignment N.graph.AdjHom ℝ :=
  fun _ _ e ↦ (N.ccap e : ℝ) * x e

/-- Evaluation of `ecapReal` on an arc. -/
theorem ecapReal_eq (x : Assignment N.graph.AdjHom ℝ) ⦃u v : V⦄ (e : N.graph.AdjHom u v) :
    N.ecapReal x e = (N.ccap e : ℝ) * x e := by
  rfl

/-- Natural-valued effective arc capacity `ccap(a) · χ_a` induced by an integral connection vector
`χ`. -/
def ecapNat (χ : Assignment N.graph.AdjHom ℕ) : Assignment N.graph.AdjHom ℕ :=
  fun _ _ e ↦ N.ccap e * χ e

/-- Evaluation of `ecapNat` on an arc. -/
theorem ecapNat_eq (χ : Assignment N.graph.AdjHom ℕ) ⦃u v : V⦄ (e : N.graph.AdjHom u v) :
    N.ecapNat χ e = N.ccap e * χ e := by
  rfl

/-- A connection vector `χ : A → ℕ` defines a valid subnetwork of `N` when `χ_a ≤ λ_a` for all
arcs `a` (`main.tex:262-263`). -/
def IsSubnetwork (χ : Assignment N.graph.AdjHom ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), χ e ≤ N.mult e

/-- Characterization of `IsSubnetwork`. -/
theorem isSubnetwork_iff {χ : Assignment N.graph.AdjHom ℕ} :
    N.IsSubnetwork χ ↔ ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), χ e ≤ N.mult e := by
  rfl

/-- The full network `χ = λ` is a valid subnetwork. -/
theorem isSubnetwork_mult : N.IsSubnetwork N.mult :=
  fun _ _ _ ↦ le_rfl

/-- Effective real capacity of the full network `λ` equals `fcapReal`. -/
theorem ecapReal_mult :
    N.ecapReal (fun _ _ e ↦ (N.mult e : ℝ)) = N.fcapReal := by
  funext u v e
  simp only [ecapReal, fcapReal, fcap, Nat.cast_mul, mul_comm]

/-- A network models full-duplex communication when every arc has a symmetric reverse arc with
equal capacity, length, and connection multiplicity (`main.tex:241-243`). -/
def IsFullDuplex : Prop :=
  ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    ∃ e' : N.graph.AdjHom v u,
      N.ccap e = N.ccap e' ∧ N.len e = N.len e' ∧ N.mult e = N.mult e'

/-- Characterization of `IsFullDuplex`. -/
theorem isFullDuplex_iff :
    N.IsFullDuplex ↔
      ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
        ∃ e' : N.graph.AdjHom v u,
          N.ccap e = N.ccap e' ∧ N.len e = N.len e' ∧ N.mult e = N.mult e' := by
  rfl

/-- A connection vector `χ` respects full-duplex symmetry when opposite-facing arcs have equal
numbers of active connections (`main.tex:322, 430`). -/
def IsFullDuplexConn {K : Type*} (χ : Assignment N.graph.AdjHom K) : Prop :=
  ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v) (e' : N.graph.AdjHom v u), χ e = χ e'

/-- Characterization of `IsFullDuplexConn`. -/
theorem isFullDuplexConn_iff {K : Type*} {χ : Assignment N.graph.AdjHom K} :
    N.IsFullDuplexConn χ ↔
      ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v) (e' : N.graph.AdjHom v u), χ e = χ e' := by
  rfl

/-- Total number of active connections `∑_{a ∈ A} χ_a` (`main.tex:263`). -/
def totalConnections [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (χ : Assignment N.graph.AdjHom ℕ) : ℕ :=
  arrowSum χ Finset.univ Finset.univ

/-- `totalConnections` as an `arrowSum`. -/
theorem totalConnections_eq_arrowSum [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (χ : Assignment N.graph.AdjHom ℕ) :
    N.totalConnections χ = arrowSum χ Finset.univ Finset.univ := by
  rfl

/-- Real-valued total number of connections `∑_{a ∈ A} x_a`. -/
def totalConnectionsReal [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (x : Assignment N.graph.AdjHom ℝ) : ℝ :=
  arrowSum x Finset.univ Finset.univ

/-- `totalConnectionsReal` as an `arrowSum`. -/
theorem totalConnectionsReal_eq_arrowSum [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (x : Assignment N.graph.AdjHom ℝ) :
    N.totalConnectionsReal x = arrowSum x Finset.univ Finset.univ := by
  rfl

/-- Number of arcs `|A|` in the network. -/
def arcCount [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)] : ℕ :=
  arrowSum (Q := N.graph.AdjHom) (fun _ _ _ ↦ (1 : ℕ)) Finset.univ Finset.univ

/-- `arcCount` as an `arrowSum`. -/
theorem arcCount_eq_arrowSum [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)] :
    N.arcCount = arrowSum (Q := N.graph.AdjHom) (fun _ _ _ ↦ (1 : ℕ)) Finset.univ Finset.univ := by
  rfl

/-- Computable `Fintype` constructor for the adjacency arrow type `D.AdjHom u v` of any decidable
digraph `D`. -/
@[instance_reducible]
def fintypeAdjHom {W : Type*} (D : Digraph W) [DecidableRel D.Adj] (u v : W) :
    Fintype (D.AdjHom u v) :=
  if h : D.Adj u v then
    ⟨{⟨h⟩}, fun x ↦ by simp [Subsingleton.elim x ⟨h⟩]⟩
  else
    ⟨∅, fun x ↦ (h x.down).elim⟩

/-- Cardinality of `D.AdjHom u v` under `fintypeAdjHom` is `1` if `D.Adj u v` and `0` otherwise. -/
theorem card_fintypeAdjHom {W : Type*} (D : Digraph W) [DecidableRel D.Adj] (u v : W) :
    @Fintype.card (D.AdjHom u v) (fintypeAdjHom D u v) = if D.Adj u v then 1 else 0 := by
  by_cases h : D.Adj u v
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have : Unique (D.AdjHom u v) := ⟨⟨⟨h⟩⟩, fun x ↦ Subsingleton.elim _ _⟩
    exact @Fintype.card_unique _ this (fintypeAdjHom D u v)
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
    have : IsEmpty (D.AdjHom u v) := ⟨fun x ↦ h x.down⟩
    exact @Fintype.card_eq_zero _ (fintypeAdjHom D u v) this

/-- Real total connections of a cast natural connection vector equals the cast natural total. -/
theorem totalConnectionsReal_cast [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (χ : Assignment N.graph.AdjHom ℕ) :
    N.totalConnectionsReal (fun _ _ e ↦ (χ e : ℝ)) = (N.totalConnections χ : ℝ) := by
  simp only [totalConnectionsReal, totalConnections, arrowSum_def, Nat.cast_sum]

end CapacitatedNetwork

/-! ### Simple Directed Paths and Subpaths -/

/-- A simple directed `s`–`t` path in a digraph `G` (`P ∈ P_{s,t}`, `main.tex:394`). -/
@[ext]
structure SimplePath {V : Type*} (G : Digraph V) (s t : V) where
  /-- The underlying directed walk in `G`. -/
  walk : ArrowWalk G.AdjHom s t
  /-- No vertex is visited twice. -/
  isPath : walk.IsPath

namespace SimplePath

variable {V : Type*} {G : Digraph V}

/-- Two simple paths with the same vertex sequence are equal. -/
theorem ext_vertices {s t : V} {p q : SimplePath G s t}
    (h : p.walk.vertices = q.walk.vertices) : p = q := by
  ext
  exact ArrowWalk.vertices_injective h

/-- The number of arcs `|P|` traversed by a simple path. -/
def edgeCount {s t : V} (p : SimplePath G s t) : ℕ :=
  p.walk.length

/-- `edgeCount` equals the underlying walk length. -/
theorem edgeCount_eq {s t : V} (p : SimplePath G s t) : p.edgeCount = p.walk.length := by
  rfl

/-- The list of arcs traversed by a simple path. -/
def arrows {s t : V} (p : SimplePath G s t) : List (Arc G) :=
  p.walk.arrows

/-- `arrows` equals the underlying walk arrows. -/
theorem arrows_eq {s t : V} (p : SimplePath G s t) : p.arrows = p.walk.arrows := by
  rfl

/-- A simple path traverses every arc at most once. -/
theorem nodup_arrows {s t : V} (p : SimplePath G s t) : p.arrows.Nodup :=
  p.isPath.nodup_arrows

/-- The length of `p.arrows` equals `p.edgeCount`. -/
@[simp]
theorem length_arrows {s t : V} (p : SimplePath G s t) : p.arrows.length = p.edgeCount :=
  p.walk.length_arrows

/-- Every path between distinct vertices traverses at least one arc. -/
theorem edgeCount_pos_of_ne {s t : V} (p : SimplePath G s t) (hst : s ≠ t) :
    0 < p.edgeCount := by
  have hne : p.walk.arrows ≠ [] := p.walk.arrows_ne_nil hst
  have : 0 < p.walk.arrows.length := List.length_pos_of_ne_nil hne
  rwa [ArrowWalk.length_arrows] at this

/-- Every path between distinct vertices contains some arc. -/
theorem exists_mem_arrows_of_ne {s t : V} (p : SimplePath G s t) (hst : s ≠ t) :
    ∃ a : Arc G, a ∈ p.arrows :=
  List.exists_mem_of_ne_nil _ (p.walk.arrows_ne_nil hst)

/-- The trivial zero-arc path at `s`. -/
def nil (s : V) : SimplePath G s s where
  walk := ArrowWalk.nil s
  isPath := ArrowWalk.isPath_nil s

/-- The arc count of the trivial path is `0`. -/
@[simp]
theorem edgeCount_nil (s : V) : (nil (G := G) s).edgeCount = 0 := by
  rfl

/-- Every simple path from `s` to `s` is the trivial path `nil s`. -/
theorem eq_nil {s : V} (p : SimplePath G s s) : p = nil s := by
  apply ext_vertices
  cases h : p.walk with
  | nil => rfl
  | cons q e =>
    have hp := p.isPath
    rw [h] at hp
    exfalso
    exact hp.target_notMem_vertices_of_cons (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ q)

/-- The single-arc simple path from `u` to `v` for distinct adjacent vertices. -/
def single {u v : V} (e : G.AdjHom u v) (huv : u ≠ v) : SimplePath G u v where
  walk := (ArrowWalk.nil u).cons e
  isPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]
    simpa using huv

/-- The vertices of `SimplePath.single e huv` are `[u, v]`. -/
@[simp]
theorem vertices_single {u v : V} (e : G.AdjHom u v) (huv : u ≠ v) :
    (single e huv).walk.vertices = [u, v] := by
  simp [single]

/-- The arc count of a single-arc path is `1`. -/
@[simp]
theorem edgeCount_single {u v : V} (e : G.AdjHom u v) (huv : u ≠ v) :
    (single e huv).edgeCount = 1 := by
  rfl

/-- The arrows list of a single-arc path is `[⟨u, v, e⟩]`. -/
@[simp]
theorem arrows_single {u v : V} (e : G.AdjHom u v) (huv : u ≠ v) :
    (single e huv).arrows = [⟨u, v, e⟩] := by
  simp [arrows, single]

/-- A simple path of arc count `1` has distinct endpoints and equals `single`. -/
theorem eq_single_of_edgeCount_eq_one {s t : V} (p : SimplePath G s t) (h : p.edgeCount = 1) :
    ∃ (e : G.AdjHom s t) (hst : s ≠ t), p = single e hst := by
  have hst : s ≠ t := by
    rintro rfl
    have heq := congrArg edgeCount (eq_nil p)
    rw [edgeCount_nil] at heq
    omega
  cases hw : p.walk with
  | nil =>
    have : p.edgeCount = 0 := by simp [edgeCount, hw]
    omega
  | @cons z _ q e =>
    have hq0 : ArrowWalk.length (Q := G.AdjHom) q = 0 := by
      have hlen : ArrowWalk.length (Q := G.AdjHom) q + 1 = 1 := by
        simpa [edgeCount, hw, ArrowWalk.length] using h
      omega
    obtain rfl : s = z := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ s z q hq0
    have hq_nil : q = ArrowWalk.nil s := by
      cases q with
      | nil => rfl
      | cons _ _ =>
        simp [ArrowWalk.length] at hq0
    subst hq_nil
    exact ⟨e, hst, by ext; exact hw⟩

/-- The type of simple `s`–`t` paths in a digraph on a finite vertex set is finite. -/
instance instFinite [Finite V] (s t : V) : Finite (SimplePath G s t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : SimplePath G s t → Σ n : Fin (Fintype.card V + 1), Fin n.1 → V :=
    fun p ↦
      ⟨⟨p.walk.vertices.length, Nat.lt_succ_of_le
          (List.Nodup.length_le_card ((ArrowWalk.isPath_def p.walk).mp p.isPath))⟩,
        fun i ↦ p.walk.vertices.get i⟩
  refine Finite.of_injective f ?_
  intro p q hpq
  apply ext_vertices
  have hlen : p.walk.vertices.length = q.walk.vertices.length := by
    have := congrArg Sigma.fst hpq
    simpa [f, Fin.ext_iff] using this
  have hfn :
      (fun i : Fin p.walk.vertices.length ↦ p.walk.vertices.get i) ≍
        (fun i : Fin q.walk.vertices.length ↦ q.walk.vertices.get i) :=
    (Sigma.mk.inj_iff.1 hpq).2
  have hget : ∀ (n : ℕ) (h1 : n < p.walk.vertices.length) (h2 : n < q.walk.vertices.length),
      p.walk.vertices.get ⟨n, h1⟩ = q.walk.vertices.get ⟨n, h2⟩ := by
    intro n h1 h2
    have heq_f : ∀ {m₁ m₂ : ℕ} (g₁ : Fin m₁ → V) (g₂ : Fin m₂ → V),
        m₁ = m₂ → g₁ ≍ g₂ → ∀ (hn1 : n < m₁) (hn2 : n < m₂), g₁ ⟨n, hn1⟩ = g₂ ⟨n, hn2⟩ := by
      rintro m _ g₁ g₂ rfl hg hn1 hn2
      exact congrFun (eq_of_heq hg) ⟨n, hn1⟩
    exact heq_f _ _ hlen hfn h1 h2
  exact List.ext_get hlen hget

/-- Uniqueness of splitting a simple path at a visited vertex `v`. -/
theorem comp_split_unique {s t v : V} (p : SimplePath G s t)
    {p₁ q₁ : ArrowWalk G.AdjHom s v} {p₂ q₂ : ArrowWalk G.AdjHom v t}
    (hp : p.walk = p₁.comp p₂) (hq : p.walk = q₁.comp q₂) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have hnodup : p.walk.vertices.Nodup := (ArrowWalk.isPath_def p.walk).mp p.isPath
  have hv1 : p.walk.vertices = p₁.vertices.dropLast ++ p₂.vertices := by
    rw [hp, ArrowWalk.vertices_comp]
  have hv2 : p.walk.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
    rw [hq, ArrowWalk.vertices_comp]
  have hp2_head : p₂.vertices = v :: p₂.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ v t p₂)
  have hq2_head : q₂.vertices = v :: q₂.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ v t q₂)
  have h1 : p₁.vertices.dropLast ++ v :: p₂.vertices.tail =
      q₁.vertices.dropLast ++ v :: q₂.vertices.tail := by
    rw [← hp2_head, ← hq2_head, ← hv1, ← hv2]
  have hnd1 : (p₁.vertices.dropLast ++ v :: p₂.vertices.tail).Nodup := by
    rwa [← hp2_head, ← hv1]
  have hv_not_p1 : v ∉ p₁.vertices.dropLast := by
    intro hmem
    rw [List.nodup_append] at hnd1
    exact hnd1.2.2 v hmem v (List.mem_cons_self ..) rfl
  have hv_not_q1 : v ∉ q₁.vertices.dropLast := by
    intro hmem
    have hnd2 : (q₁.vertices.dropLast ++ v :: q₂.vertices.tail).Nodup := by
      rwa [← h1]
    rw [List.nodup_append] at hnd2
    exact hnd2.2.2 v hmem v (List.mem_cons_self ..) rfl
  have hlen_eq : p₁.vertices.dropLast.length = q₁.vertices.dropLast.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l ↦ l[p₁.vertices.dropLast.length]?) h1
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
      rw [List.getElem?_append_left hlt] at hget
      exact hv_not_q1 (List.mem_of_getElem? hget.symm)
    · have hget := congrArg (fun l ↦ l[q₁.vertices.dropLast.length]?) h1
      rw [List.getElem?_append_left hgt] at hget
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
      exact hv_not_p1 (List.mem_of_getElem? hget)
  have hdrop : p₁.vertices.dropLast = q₁.vertices.dropLast := by
    have := congrArg (List.take p₁.vertices.dropLast.length) h1
    rw [List.take_left, hlen_eq, List.take_left] at this
    exact this
  have htail : v :: p₂.vertices.tail = v :: q₂.vertices.tail := by
    rw [hdrop] at h1
    exact List.append_cancel_left h1
  have hp1_eq : p₁ = q₁ := by
    apply ArrowWalk.vertices_injective
    have hp1_end : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ p₁
    have hq1_end : q₁.vertices.dropLast ++ [v] = q₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨G.AdjHom⟩ _ _ q₁
    rw [← hp1_end, ← hq1_end, hdrop]
  have hp2_eq : p₂ = q₂ := by
    apply ArrowWalk.vertices_injective
    rw [hp2_head, hq2_head, htail]
  exact ⟨hp1_eq, hp2_eq⟩

/-- Prefix subpath `P⟨s, v⟩` of a simple `s`–`t` path `P` ending at `v ∈ V(P)`
(`main.tex:550`). -/
noncomputable def prefixSubpath {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) : SimplePath G s v :=
  let h := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s t p.walk v hv
  ⟨h.choose, by
    have hspec := h.choose_spec
    obtain ⟨p₂, hp⟩ := hspec
    exact (hp ▸ p.isPath).of_comp_left⟩

/-- Suffix subpath `P⟨v, t⟩` of a simple `s`–`t` path `P` starting at `v ∈ V(P)`
(`main.tex:550`). -/
noncomputable def suffixSubpath {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) : SimplePath G v t :=
  let h := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s t p.walk v hv
  ⟨h.choose_spec.choose, by
    have hp := h.choose_spec.choose_spec
    exact (hp ▸ p.isPath).of_comp_right⟩

/-- Composing `prefixSubpath` and `suffixSubpath` recovers the original walk. -/
theorem prefixSubpath_comp_suffixSubpath {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) :
    (p.prefixSubpath v hv).walk.comp (p.suffixSubpath v hv).walk = p.walk := by
  exact (@Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ s t p.walk v hv
    |>.choose_spec.choose_spec).symm

/-- Any walk decomposition `p.walk = p₁.comp p₂` identifies `p₁` with `prefixSubpath` and `p₂`
with `suffixSubpath`. -/
theorem eq_prefix_suffix_of_comp {s t v : V} (p : SimplePath G s t) (hv : v ∈ p.walk.vertices)
    {p₁ : ArrowWalk G.AdjHom s v} {p₂ : ArrowWalk G.AdjHom v t}
    (hcomp : p.walk = p₁.comp p₂) :
    (p.prefixSubpath v hv).walk = p₁ ∧ (p.suffixSubpath v hv).walk = p₂ :=
  p.comp_split_unique (p.prefixSubpath_comp_suffixSubpath v hv).symm hcomp

/-- The arrows of `p` are the concatenation of the arrows of `prefixSubpath` and
`suffixSubpath`. -/
theorem arrows_prefix_append_suffix {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) :
    (p.prefixSubpath v hv).arrows ++ (p.suffixSubpath v hv).arrows = p.arrows := by
  rw [arrows, arrows, arrows, ← ArrowWalk.arrows_comp, p.prefixSubpath_comp_suffixSubpath v hv]

/-- Every arrow of `prefixSubpath` lies in `p.arrows`. -/
theorem mem_arrows_of_mem_prefix {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) {a : Arc G} (ha : a ∈ (p.prefixSubpath v hv).arrows) :
    a ∈ p.arrows := by
  rw [← p.arrows_prefix_append_suffix v hv]
  exact List.mem_append_left _ ha

/-- Every arrow of `suffixSubpath` lies in `p.arrows`. -/
theorem mem_arrows_of_mem_suffix {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) {a : Arc G} (ha : a ∈ (p.suffixSubpath v hv).arrows) :
    a ∈ p.arrows := by
  rw [← p.arrows_prefix_append_suffix v hv]
  exact List.mem_append_right _ ha

/-- Arc counts add across prefix and suffix subpaths. -/
theorem edgeCount_prefix_add_suffix {s t : V} (p : SimplePath G s t) (v : V)
    (hv : v ∈ p.walk.vertices) :
    (p.prefixSubpath v hv).edgeCount + (p.suffixSubpath v hv).edgeCount = p.edgeCount := by
  rw [← length_arrows, ← length_arrows, ← length_arrows, ← List.length_append,
    p.arrows_prefix_append_suffix v hv]

end SimplePath

/-! ### Helper Lemmas on Lists and Sums -/

private theorem nodup_of_toFinset_card_eq_length {α : Type*} [DecidableEq α]
    {l : List α} (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ l
    · have ha' : a ∈ l.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem ha'] at h
      have hle := List.toFinset_card_le l
      omega
    · have ha' : a ∉ l.toFinset := by simpa using ha
      rw [Finset.card_insert_of_notMem ha'] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private theorem sum_toFinset_le_list_sum {α : Type*} [DecidableEq α]
    (f : α → ℕ) (l : List α) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx]
      omega
    · rw [Finset.sum_insert hx]
      omega

private theorem sum_toFinset_lt_list_sum_of_not_nodup {α : Type*} [DecidableEq α]
    (f : α → ℕ) (hf : ∀ a, 0 < f a) {l : List α} (hnd : ¬ l.Nodup) :
    ∑ a ∈ l.toFinset, f a < (l.map f).sum := by
  induction l with
  | nil => exact (hnd List.nodup_nil).elim
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ xs
    · have hx' : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
      rw [Finset.insert_eq_of_mem hx']
      have hle := sum_toFinset_le_list_sum f xs
      have hpos := hf x
      omega
    · have hx' : x ∉ xs.toFinset := by simpa using hx
      rw [Finset.sum_insert hx']
      have hndxs : ¬ xs.Nodup := fun hxs ↦ hnd (List.nodup_cons.mpr ⟨hx, hxs⟩)
      have hlt := ih hndxs
      omega

/-! ### Metric Length, Path Order, and Shortest Paths -/

namespace CapacitatedNetwork

variable {V : Type*} (N : CapacitatedNetwork V)

/-- Total metric length `len(P) := ∑_{a ∈ P} len(a)` of a simple path `P` (`main.tex:517`). -/
def pathLen {s t : V} (p : SimplePath N.graph s t) : ℕ :=
  (p.arrows.map fun a ↦ N.len a.2.2).sum

/-- `pathLen` as a sum over `p.arrows`. -/
theorem pathLen_eq {s t : V} (p : SimplePath N.graph s t) :
    N.pathLen p = (p.arrows.map fun a ↦ N.len a.2.2).sum := by
  rfl

/-- Total metric length of a general directed walk. -/
def walkLen {s t : V} (w : ArrowWalk N.graph.AdjHom s t) : ℕ :=
  (w.arrows.map fun a ↦ N.len a.2.2).sum

/-- `walkLen` as a sum over `w.arrows`. -/
theorem walkLen_eq {s t : V} (w : ArrowWalk N.graph.AdjHom s t) :
    N.walkLen w = (w.arrows.map fun a ↦ N.len a.2.2).sum := by
  rfl

/-- `walkLen` of `p.walk` equals `pathLen p`. -/
theorem walkLen_eq_pathLen {s t : V} (p : SimplePath N.graph s t) :
    N.walkLen p.walk = N.pathLen p := by
  rfl

/-- `walkLen` is additive under walk composition. -/
theorem walkLen_comp {s v t : V} (w₁ : ArrowWalk N.graph.AdjHom s v)
    (w₂ : ArrowWalk N.graph.AdjHom v t) :
    N.walkLen (w₁.comp w₂) = N.walkLen w₁ + N.walkLen w₂ := by
  simp only [walkLen, ArrowWalk.arrows_comp, List.map_append, List.sum_append]

/-- `pathLen` is additive across prefix and suffix subpaths. -/
theorem pathLen_prefix_add_suffix {s t : V} (p : SimplePath N.graph s t) (v : V)
    (hv : v ∈ p.walk.vertices) :
    N.pathLen (p.prefixSubpath v hv) + N.pathLen (p.suffixSubpath v hv) = N.pathLen p := by
  simp only [pathLen, ← List.sum_append, ← List.map_append, p.arrows_prefix_append_suffix v hv]

/-- `pathLen` of a single-arc path equals the arc's length. -/
@[simp]
theorem pathLen_single {u v : V} (e : N.graph.AdjHom u v) (huv : u ≠ v) :
    N.pathLen (SimplePath.single e huv) = N.len e := by
  simp [pathLen, SimplePath.arrows_single]

/-- Every simple path of arc count at least `k` has metric length at least `k`. -/
theorem edgeCount_le_pathLen {s t : V} (p : SimplePath N.graph s t) :
    p.edgeCount ≤ N.pathLen p := by
  rw [← p.length_arrows, pathLen]
  induction p.arrows with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hpos : 1 ≤ N.len a.2.2 := N.len_pos a.2.2
    omega

/-- When all arc lengths equal `1`, `pathLen p = p.edgeCount`. -/
theorem pathLen_eq_edgeCount_of_unit (hunit : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), N.len e = 1)
    {s t : V} (p : SimplePath N.graph s t) :
    N.pathLen p = p.edgeCount := by
  rw [pathLen, ← p.length_arrows]
  induction p.arrows with
  | nil => simp
  | cons a l ih =>
    simp [hunit a.2.2, ih, Nat.add_comm]

/-- Removing cycles from a walk produces a simple path of no greater metric length, and strictly
smaller metric length whenever the walk was not already a simple path. -/
theorem exists_simplePath_walkLen_le {s t : V} (w : ArrowWalk N.graph.AdjHom s t) :
    ∃ p : SimplePath N.graph s t,
      p.arrows ⊆ w.arrows ∧ N.pathLen p ≤ N.walkLen w ∧
        (¬ w.IsPath → N.pathLen p < N.walkLen w) := by
  classical
  obtain ⟨w', hw', hsub⟩ := ArrowWalk.exists_isPath_arrows_subset w
  have hsub_fin : w'.arrows.toFinset ⊆ w.arrows.toFinset := fun a ha ↦
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp ha))
  refine ⟨⟨w', hw'⟩, hsub, ?_, ?_⟩
  · calc
      N.pathLen ⟨w', hw'⟩ = ∑ a ∈ w'.arrows.toFinset, N.len a.2.2 := by
        rw [pathLen, SimplePath.arrows, List.sum_toFinset _ hw'.nodup_arrows]
      _ ≤ ∑ a ∈ w.arrows.toFinset, N.len a.2.2 :=
        Finset.sum_le_sum_of_subset hsub_fin
      _ ≤ N.walkLen w := sum_toFinset_le_list_sum (fun a : Arc N.graph ↦ N.len a.2.2) w.arrows
  · intro hnot
    have hlt_len : w'.arrows.length < w.arrows.length := by
      have hlen_le : w'.arrows.length ≤ w.arrows.length := by
        calc
          w'.arrows.length = w'.arrows.toFinset.card :=
            (List.toFinset_card_of_nodup hw'.nodup_arrows).symm
          _ ≤ w.arrows.toFinset.card := Finset.card_le_card hsub_fin
          _ ≤ w.arrows.length := List.toFinset_card_le _
      rcases lt_or_eq_of_le hlen_le with hlt | heq
      · exact hlt
      · exfalso
        have hlen_w : w'.length = w.length := by
          simpa [ArrowWalk.length_arrows] using heq
        have hcard_a : w.arrows.toFinset.card = w.arrows.length := by
          apply le_antisymm (List.toFinset_card_le _)
          calc
            w.arrows.length = w'.arrows.length := heq.symm
            _ = w'.arrows.toFinset.card := (List.toFinset_card_of_nodup hw'.nodup_arrows).symm
            _ ≤ w.arrows.toFinset.card := Finset.card_le_card hsub_fin
        have hdup_a : w.arrows.Nodup := nodup_of_toFinset_card_eq_length hcard_a
        have heq_fin : w'.arrows.toFinset = w.arrows.toFinset := by
          apply Finset.eq_of_subset_of_card_le hsub_fin
          rw [List.toFinset_card_of_nodup hw'.nodup_arrows,
            List.toFinset_card_of_nodup hdup_a, heq]
        have hsub_rev : w.arrows ⊆ w'.arrows := by
          intro a ha
          exact List.mem_toFinset.mp (heq_fin.symm ▸ List.mem_toFinset.mpr ha)
        have hvert_sub : w.vertices ⊆ w'.vertices :=
          ArrowWalk.vertices_subset_of_arrows_subset hsub_rev
        have hvert_sub' : w'.vertices ⊆ w.vertices :=
          ArrowWalk.vertices_subset_of_arrows_subset hsub
        have hvert_len : w.vertices.length = w'.vertices.length := by
          rw [ArrowWalk.vertices_eq_cons_map_target_arrows w,
            ArrowWalk.vertices_eq_cons_map_target_arrows w']
          simp [heq]
        have hcard_v : w.vertices.toFinset.card = w.vertices.length := by
          apply le_antisymm (List.toFinset_card_le _)
          calc
            w.vertices.length = w'.vertices.length := hvert_len
            _ = w'.vertices.toFinset.card :=
              (List.toFinset_card_of_nodup ((ArrowWalk.isPath_def w').mp hw')).symm
            _ ≤ w.vertices.toFinset.card := Finset.card_le_card fun x hx ↦
              List.mem_toFinset.mpr (hvert_sub' (List.mem_toFinset.mp hx))
        exact hnot ((ArrowWalk.isPath_def w).mpr (nodup_of_toFinset_card_eq_length hcard_v))
    by_cases hdup : w.arrows.Nodup
    · have hssub : w'.arrows.toFinset ⊂ w.arrows.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub_fin, fun heq ↦ ?_⟩
        have hc := congrArg Finset.card heq
        rw [List.toFinset_card_of_nodup hw'.nodup_arrows,
          List.toFinset_card_of_nodup hdup] at hc
        omega
      obtain ⟨a₀, ha₀w, ha₀w'⟩ := Finset.exists_of_ssubset hssub
      have hpos : 0 < N.len a₀.2.2 := N.len_pos a₀.2.2
      have hsub_erase : w'.arrows.toFinset ⊆ w.arrows.toFinset.erase a₀ :=
        Finset.subset_erase.mpr ⟨hsub_fin, ha₀w'⟩
      let wlen : Arc N.graph → ℕ := fun a ↦ N.len a.2.2
      have hlt_sum : ∑ a ∈ w'.arrows.toFinset, wlen a < ∑ a ∈ w.arrows.toFinset, wlen a := by
        have hsum_er : ∑ a ∈ w'.arrows.toFinset, wlen a ≤
            ∑ a ∈ w.arrows.toFinset.erase a₀, wlen a :=
          Finset.sum_le_sum_of_subset hsub_erase
        have hadd := Finset.add_sum_erase w.arrows.toFinset wlen ha₀w
        have hpos' : 0 < wlen a₀ := hpos
        omega
      calc
        N.pathLen ⟨w', hw'⟩ = ∑ a ∈ w'.arrows.toFinset, wlen a := by
          rw [pathLen, SimplePath.arrows, List.sum_toFinset _ hw'.nodup_arrows]
        _ < ∑ a ∈ w.arrows.toFinset, wlen a := hlt_sum
        _ = N.walkLen w := by
          rw [walkLen, List.sum_toFinset _ hdup]
    · have hlt_dup := sum_toFinset_lt_list_sum_of_not_nodup
        (fun a : Arc N.graph ↦ N.len a.2.2) (fun a ↦ N.len_pos a.2.2) hdup
      calc
        N.pathLen ⟨w', hw'⟩ = ∑ a ∈ w'.arrows.toFinset, N.len a.2.2 := by
          rw [pathLen, SimplePath.arrows, List.sum_toFinset _ hw'.nodup_arrows]
        _ ≤ ∑ a ∈ w.arrows.toFinset, N.len a.2.2 := Finset.sum_le_sum_of_subset hsub_fin
        _ < N.walkLen w := hlt_dup

end CapacitatedNetwork

/-- A strict total order `≺` on simple `s`–`t` paths compatible with arc lengths `len`, modeling
the unique-shortest-path tie-breaking assumption (`main.tex:391-393`). -/
@[ext]
structure PathOrder {V : Type*} (N : CapacitatedNetwork V) where
  /-- Strict comparison `P ≺ Q` on simple `s`–`t` paths. -/
  lt : ∀ ⦃s t : V⦄, SimplePath N.graph s t → SimplePath N.graph s t → Prop
  /-- Irreflexivity of `≺`. -/
  irrefl : ∀ ⦃s t : V⦄ (p : SimplePath N.graph s t), ¬ lt p p
  /-- Transitivity of `≺`. -/
  trans : ∀ ⦃s t : V⦄ {p q r : SimplePath N.graph s t}, lt p q → lt q r → lt p r
  /-- Trichotomy of `≺`. -/
  trichotomous : ∀ ⦃s t : V⦄ (p q : SimplePath N.graph s t), lt p q ∨ p = q ∨ lt q p
  /-- Compatibility with `pathLen`: shorter paths precede longer paths. -/
  of_pathLen_lt : ∀ ⦃s t : V⦄ {p q : SimplePath N.graph s t}, N.pathLen p < N.pathLen q → lt p q

namespace PathOrder

variable {V : Type*} {N : CapacitatedNetwork V}

/-- Asymmetry of `≺`. -/
theorem asymm (ord : PathOrder N) {s t : V} {p q : SimplePath N.graph s t}
    (h : ord.lt p q) : ¬ ord.lt q p :=
  fun h' ↦ ord.irrefl p (ord.trans h h')

/-- `p ≺ q` implies `N.pathLen p ≤ N.pathLen q`. -/
theorem pathLen_le_of_lt (ord : PathOrder N) {s t : V} {p q : SimplePath N.graph s t}
    (h : ord.lt p q) : N.pathLen p ≤ N.pathLen q := by
  by_contra hgt
  exact ord.asymm h (ord.of_pathLen_lt (Nat.lt_of_not_le hgt))

/-- Subpath-consistency of tie-breaking: replacing a subpath by a `≺`-smaller subpath (when the
resulting composition is still a simple path) yields a `≺`-smaller simple path. -/
def IsSubpathConsistent (ord : PathOrder N) : Prop :=
  (∀ ⦃s v t : V⦄ (p₁ q₁ : SimplePath N.graph s v) (p₂ : SimplePath N.graph v t)
      (hp : (p₁.walk.comp p₂.walk).IsPath) (hq : (q₁.walk.comp p₂.walk).IsPath),
      ord.lt p₁ q₁ → ord.lt ⟨p₁.walk.comp p₂.walk, hp⟩ ⟨q₁.walk.comp p₂.walk, hq⟩) ∧
  (∀ ⦃s v t : V⦄ (p₁ : SimplePath N.graph s v) (p₂ q₂ : SimplePath N.graph v t)
      (hp : (p₁.walk.comp p₂.walk).IsPath) (hq : (p₁.walk.comp q₂.walk).IsPath),
      ord.lt p₂ q₂ → ord.lt ⟨p₁.walk.comp p₂.walk, hp⟩ ⟨p₁.walk.comp q₂.walk, hq⟩)

/-- Whenever metric path lengths are injective on every `SimplePath N.graph s t`, every
length-compatible `PathOrder` is automatically subpath-consistent. -/
theorem isSubpathConsistent_of_pathLen_injective (ord : PathOrder N)
    (hinj : ∀ s t (p q : SimplePath N.graph s t), N.pathLen p = N.pathLen q → p = q) :
    ord.IsSubpathConsistent := by
  refine ⟨fun s v t p₁ q₁ p₂ hp hq hlt ↦ ?_, fun s v t p₁ p₂ q₂ hp hq hlt ↦ ?_⟩
  · have hlen_lt : N.pathLen p₁ < N.pathLen q₁ := by
      rcases lt_or_eq_of_le (ord.pathLen_le_of_lt hlt) with h | heq
      · exact h
      · exact (ord.irrefl p₁ (hinj s v p₁ q₁ heq ▸ hlt)).elim
    apply ord.of_pathLen_lt
    change N.walkLen (p₁.walk.comp p₂.walk) < N.walkLen (q₁.walk.comp p₂.walk)
    rw [N.walkLen_comp, N.walkLen_comp, N.walkLen_eq_pathLen, N.walkLen_eq_pathLen,
      N.walkLen_eq_pathLen]
    omega
  · have hlen_lt : N.pathLen p₂ < N.pathLen q₂ := by
      rcases lt_or_eq_of_le (ord.pathLen_le_of_lt hlt) with h | heq
      · exact h
      · exact (ord.irrefl p₂ (hinj v t p₂ q₂ heq ▸ hlt)).elim
    apply ord.of_pathLen_lt
    change N.walkLen (p₁.walk.comp p₂.walk) < N.walkLen (p₁.walk.comp q₂.walk)
    rw [N.walkLen_comp, N.walkLen_comp, N.walkLen_eq_pathLen, N.walkLen_eq_pathLen,
      N.walkLen_eq_pathLen]
    omega

/-- One-shortest arc lengths (`main.tex:689, 709`): for every direct arc `e = (u, v)` (`u ≠ v`),
no simple `u`–`v` path precedes the single-arc path `[u, v]` under `≺`. -/
def IsOneShortest (ord : PathOrder N) : Prop :=
  ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v) (huv : u ≠ v) (q : SimplePath N.graph u v),
    ¬ ord.lt q (SimplePath.single e huv)

/-- Characterization of `IsOneShortest`. -/
theorem isOneShortest_iff {ord : PathOrder N} :
    ord.IsOneShortest ↔
      ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v) (huv : u ≠ v) (q : SimplePath N.graph u v),
        ¬ ord.lt q (SimplePath.single e huv) := by
  rfl

/-- Unit arc lengths (`len ≡ 1`) are always one-shortest under any length-compatible `PathOrder`. -/
theorem isOneShortest_of_unit_len (ord : PathOrder N)
    (hunit : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), N.len e = 1) :
    ord.IsOneShortest := by
  intro u v e huv q hlt
  have hlen : N.pathLen q ≤ 1 := by
    simpa [hunit e] using ord.pathLen_le_of_lt hlt
  have hec : q.edgeCount ≤ 1 := by
    rwa [N.pathLen_eq_edgeCount_of_unit hunit] at hlen
  have hpos : 0 < q.edgeCount := q.edgeCount_pos_of_ne huv
  have heq1 : q.edgeCount = 1 := by omega
  obtain ⟨e', _, rfl⟩ := q.eq_single_of_edgeCount_eq_one heq1
  have : e' = e := Subsingleton.elim _ _
  subst this
  exact ord.irrefl _ hlt

end PathOrder

/-! ### Active Paths, SPR-Routability, F-SPND, MCF, TOCA, and MLU -/

namespace CapacitatedNetwork

variable {V : Type*} (N : CapacitatedNetwork V)

/-- A simple path `p` is active under connection vector `χ` when every arc of `p` has at least one
active connection (`main.tex:416`). -/
def IsActivePath (χ : Assignment N.graph.AdjHom ℕ) {s t : V} (p : SimplePath N.graph s t) : Prop :=
  ∀ a ∈ p.arrows, 0 < χ a.2.2

/-- Characterization of `IsActivePath`. -/
theorem isActivePath_iff {χ : Assignment N.graph.AdjHom ℕ} {s t : V} {p : SimplePath N.graph s t} :
    N.IsActivePath χ p ↔ ∀ a ∈ p.arrows, 0 < χ a.2.2 := by
  rfl

/-- `p` is the unique `≺`-shortest active `s`–`t` path under `χ`. -/
def IsShortestActivePath (ord : PathOrder N) (χ : Assignment N.graph.AdjHom ℕ) {s t : V}
    (p : SimplePath N.graph s t) : Prop :=
  N.IsActivePath χ p ∧ ∀ q : SimplePath N.graph s t, N.IsActivePath χ q → q = p ∨ ord.lt p q

/-- Characterization of `IsShortestActivePath`. -/
theorem isShortestActivePath_iff {ord : PathOrder N} {χ : Assignment N.graph.AdjHom ℕ} {s t : V}
    {p : SimplePath N.graph s t} :
    N.IsShortestActivePath ord χ p ↔
      N.IsActivePath χ p ∧
        ∀ q : SimplePath N.graph s t, N.IsActivePath χ q → q = p ∨ ord.lt p q := by
  rfl

/-- Shortest active paths are unique. -/
theorem IsShortestActivePath.unique {ord : PathOrder N} {χ : Assignment N.graph.AdjHom ℕ}
    {s t : V} {p q : SimplePath N.graph s t}
    (hp : N.IsShortestActivePath ord χ p) (hq : N.IsShortestActivePath ord χ q) : p = q := by
  rcases hp.2 q hq.1 with rfl | hlt
  · rfl
  · rcases hq.2 p hp.1 with rfl | hgt
    · rfl
    · exact (ord.asymm hlt hgt).elim

/-- On a finite vertex set, any nonempty family of active `s`–`t` paths admits a unique
`≺`-shortest active `s`–`t` path. -/
theorem exists_isShortestActivePath [Finite V] (ord : PathOrder N)
    (χ : Assignment N.graph.AdjHom ℕ) {s t : V}
    (hex : ∃ p : SimplePath N.graph s t, N.IsActivePath χ p) :
    ∃ p : SimplePath N.graph s t, N.IsShortestActivePath ord χ p := by
  classical
  have : Fintype (SimplePath N.graph s t) := Fintype.ofFinite _
  let S : Finset (SimplePath N.graph s t) := Finset.univ.filter (N.IsActivePath χ)
  have hS : S.Nonempty := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hmin : ∀ (A : Finset (SimplePath N.graph s t)), A.Nonempty →
      ∃ p ∈ A, ∀ q ∈ A, q = p ∨ ord.lt p q := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert x A hx ih =>
      intro _
      by_cases hA : A.Nonempty
      · obtain ⟨p, hpA, hpmin⟩ := ih hA
        rcases ord.trichotomous x p with hxp | rfl | hpx
        · refine ⟨x, Finset.mem_insert_self _ _, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqA
          · exact Or.inl rfl
          · rcases hpmin q hqA with rfl | hpq
            · exact Or.inr hxp
            · exact Or.inr (ord.trans hxp hpq)
        · exact ⟨x, Finset.mem_insert_self _ _, fun q hq ↦ by
            rcases Finset.mem_insert.mp hq with rfl | hqA
            · exact Or.inl rfl
            · exact hpmin q hqA⟩
        · refine ⟨p, Finset.mem_insert_of_mem hpA, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqA
          · exact Or.inr hpx
          · exact hpmin q hqA
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        subst hA
        exact ⟨x, Finset.mem_singleton_self _, fun q hq ↦ Or.inl (Finset.mem_singleton.mp hq)⟩
  obtain ⟨p, hpS, hpmin⟩ := hmin S hS
  exact ⟨p, (Finset.mem_filter.mp hpS).2, fun q hq ↦
    hpmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)⟩

/-- Optimal substructure for prefix subpaths: under a subpath-consistent `PathOrder`, the prefix
`P⟨s, v⟩` of the shortest active `s`–`t` path `P` is the shortest active `s`–`v` path. -/
theorem shortest_prefix_of_subpathConsistent {ord : PathOrder N} (hcons : ord.IsSubpathConsistent)
    {χ : Assignment N.graph.AdjHom ℕ} {s t : V} {p : SimplePath N.graph s t}
    (hp : N.IsShortestActivePath ord χ p) (v : V) (hv : v ∈ p.walk.vertices) :
    N.IsShortestActivePath ord χ (p.prefixSubpath v hv) := by
  refine ⟨fun a ha ↦ hp.1 a (p.mem_arrows_of_mem_prefix v hv ha), fun q hq ↦ ?_⟩
  rcases ord.trichotomous (p.prefixSubpath v hv) q with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq.symm
  · exfalso
    let w : ArrowWalk N.graph.AdjHom s t := q.walk.comp (p.suffixSubpath v hv).walk
    have hw_act : ∀ a ∈ w.arrows, 0 < χ a.2.2 := by
      intro a ha
      rw [ArrowWalk.arrows_comp, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hq a ha
      · exact hp.1 a (p.mem_arrows_of_mem_suffix v hv ha)
    by_cases hpath : w.IsPath
    · let r : SimplePath N.graph s t := ⟨w, hpath⟩
      have hr_lt : ord.lt r p := by
        have hcomp_isPath :
            ((p.prefixSubpath v hv).walk.comp (p.suffixSubpath v hv).walk).IsPath := by
          rw [p.prefixSubpath_comp_suffixSubpath v hv]
          exact p.isPath
        have hcomp_eq : (⟨(p.prefixSubpath v hv).walk.comp (p.suffixSubpath v hv).walk,
            hcomp_isPath⟩ : SimplePath N.graph s t) = p := by
          ext; exact p.prefixSubpath_comp_suffixSubpath v hv
        have h := hcons.1 q (p.prefixSubpath v hv) (p.suffixSubpath v hv) hpath hcomp_isPath hgt
        exact Eq.mp (congrArg (ord.lt r) hcomp_eq) h
      rcases hp.2 r hw_act with hrp | hpr
      · rw [hrp] at hr_lt
        exact ord.irrefl _ hr_lt
      · exact ord.asymm hr_lt hpr
    · obtain ⟨r, hrsub, _, hrlt⟩ := N.exists_simplePath_walkLen_le w
      have hr_act : N.IsActivePath χ r := fun a ha ↦ hw_act a (hrsub ha)
      have hqlen : N.pathLen q ≤ N.pathLen (p.prefixSubpath v hv) := ord.pathLen_le_of_lt hgt
      have hwlen : N.walkLen w ≤ N.pathLen p := by
        rw [N.walkLen_comp, N.walkLen_eq_pathLen, N.walkLen_eq_pathLen,
          ← N.pathLen_prefix_add_suffix p v hv]
        omega
      have hr_lt : ord.lt r p := ord.of_pathLen_lt (lt_of_lt_of_le (hrlt hpath) hwlen)
      rcases hp.2 r hr_act with rfl | hpr
      · exact ord.irrefl _ hr_lt
      · exact ord.asymm hr_lt hpr

/-- Optimal substructure for suffix subpaths: under a subpath-consistent `PathOrder`, the suffix
`P⟨v, t⟩` of the shortest active `s`–`t` path `P` is the shortest active `v`–`t` path. -/
theorem shortest_suffix_of_subpathConsistent {ord : PathOrder N} (hcons : ord.IsSubpathConsistent)
    {χ : Assignment N.graph.AdjHom ℕ} {s t : V} {p : SimplePath N.graph s t}
    (hp : N.IsShortestActivePath ord χ p) (v : V) (hv : v ∈ p.walk.vertices) :
    N.IsShortestActivePath ord χ (p.suffixSubpath v hv) := by
  refine ⟨fun a ha ↦ hp.1 a (p.mem_arrows_of_mem_suffix v hv ha), fun q hq ↦ ?_⟩
  rcases ord.trichotomous (p.suffixSubpath v hv) q with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq.symm
  · exfalso
    let w : ArrowWalk N.graph.AdjHom s t := (p.prefixSubpath v hv).walk.comp q.walk
    have hw_act : ∀ a ∈ w.arrows, 0 < χ a.2.2 := by
      intro a ha
      rw [ArrowWalk.arrows_comp, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hp.1 a (p.mem_arrows_of_mem_prefix v hv ha)
      · exact hq a ha
    by_cases hpath : w.IsPath
    · let r : SimplePath N.graph s t := ⟨w, hpath⟩
      have hr_lt : ord.lt r p := by
        have hcomp_isPath :
            ((p.prefixSubpath v hv).walk.comp (p.suffixSubpath v hv).walk).IsPath := by
          rw [p.prefixSubpath_comp_suffixSubpath v hv]
          exact p.isPath
        have hcomp_eq : (⟨(p.prefixSubpath v hv).walk.comp (p.suffixSubpath v hv).walk,
            hcomp_isPath⟩ : SimplePath N.graph s t) = p := by
          ext; exact p.prefixSubpath_comp_suffixSubpath v hv
        have h := hcons.2 (p.prefixSubpath v hv) q (p.suffixSubpath v hv) hpath hcomp_isPath hgt
        exact Eq.mp (congrArg (ord.lt r) hcomp_eq) h
      rcases hp.2 r hw_act with hrp | hpr
      · rw [hrp] at hr_lt
        exact ord.irrefl _ hr_lt
      · exact ord.asymm hr_lt hpr
    · obtain ⟨r, hrsub, _, hrlt⟩ := N.exists_simplePath_walkLen_le w
      have hr_act : N.IsActivePath χ r := fun a ha ↦ hw_act a (hrsub ha)
      have hqlen : N.pathLen q ≤ N.pathLen (p.suffixSubpath v hv) := ord.pathLen_le_of_lt hgt
      have hwlen : N.walkLen w ≤ N.pathLen p := by
        rw [N.walkLen_comp, N.walkLen_eq_pathLen, N.walkLen_eq_pathLen,
          ← N.pathLen_prefix_add_suffix p v hv]
        omega
      have hr_lt : ord.lt r p := ord.of_pathLen_lt (lt_of_lt_of_le (hrlt hpath) hwlen)
      rcases hp.2 r hr_act with rfl | hpr
      · exact ord.irrefl _ hr_lt
      · exact ord.asymm hr_lt hpr

/-- Traffic matrix `T` is SPR-routable in the subnetwork `(N, χ)` if every terminal pair
`(s, t)` with `T s t > 0` has a shortest active `s`–`t` path `P*_{s,t}` and the total demand
routed over each arc `a` does not exceed `χ_a · ccap(a)` (`main.tex:256, 260-264`). -/
def IsSPRRoutable [Fintype V] [DecidableEq V] (ord : PathOrder N)
    (χ : Assignment N.graph.AdjHom ℕ) (T : TrafficMatrix V) : Prop :=
  ∃ route : ∀ s t, 0 < T s t → SimplePath N.graph s t,
    (∀ s t (h : 0 < T s t), N.IsShortestActivePath ord χ (route s t h)) ∧
    ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
      (∑ s : V, ∑ t : V,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0) ≤ N.ccap e * χ e

/-- Characterization of `IsSPRRoutable`. -/
theorem isSPRRoutable_iff [Fintype V] [DecidableEq V] {ord : PathOrder N}
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V} :
    N.IsSPRRoutable ord χ T ↔
      ∃ route : ∀ s t, 0 < T s t → SimplePath N.graph s t,
        (∀ s t (h : 0 < T s t), N.IsShortestActivePath ord χ (route s t h)) ∧
        ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
          (∑ s : V, ∑ t : V,
            if h : 0 < T s t then
              if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
            else 0) ≤ N.ccap e * χ e := by
  rfl

/-- A subnetwork `χ` is feasible for SPND on `(N, ord, T)` (`main.tex:260-264`). -/
def IsSPNDFeasible [Fintype V] [DecidableEq V] (ord : PathOrder N)
    (χ : Assignment N.graph.AdjHom ℕ) (T : TrafficMatrix V) : Prop :=
  N.IsSubnetwork χ ∧ N.IsSPRRoutable ord χ T

/-- Characterization of `IsSPNDFeasible`. -/
theorem isSPNDFeasible_iff [Fintype V] [DecidableEq V] {ord : PathOrder N}
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V} :
    N.IsSPNDFeasible ord χ T ↔ N.IsSubnetwork χ ∧ N.IsSPRRoutable ord χ T := by
  rfl

/-- A subnetwork `χ` is feasible for F-SPND (Fixed-Shortest-Paths Network Design, `main.tex:275`):
it is a valid subnetwork in which the full-network shortest path for every terminal pair remains
active and carries all traffic within capacity. -/
def IsFSPNDFeasible [Fintype V] [DecidableEq V] (ord : PathOrder N)
    (χ : Assignment N.graph.AdjHom ℕ) (T : TrafficMatrix V) : Prop :=
  N.IsSubnetwork χ ∧
  ∃ route : ∀ s t, 0 < T s t → SimplePath N.graph s t,
    (∀ s t (h : 0 < T s t), N.IsShortestActivePath ord N.mult (route s t h)) ∧
    (∀ s t (h : 0 < T s t), N.IsActivePath χ (route s t h)) ∧
    ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
      (∑ s : V, ∑ t : V,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0) ≤ N.ccap e * χ e

/-- Characterization of `IsFSPNDFeasible`. -/
theorem isFSPNDFeasible_iff [Fintype V] [DecidableEq V] {ord : PathOrder N}
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V} :
    N.IsFSPNDFeasible ord χ T ↔
      N.IsSubnetwork χ ∧
      ∃ route : ∀ s t, 0 < T s t → SimplePath N.graph s t,
        (∀ s t (h : 0 < T s t), N.IsShortestActivePath ord N.mult (route s t h)) ∧
        (∀ s t (h : 0 < T s t), N.IsActivePath χ (route s t h)) ∧
        ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
          (∑ s : V, ∑ t : V,
            if h : 0 < T s t then
              if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
            else 0) ≤ N.ccap e * χ e := by
  rfl

/-- Every F-SPND feasible subnetwork is SPND feasible: keeping all full-network shortest paths
active preserves them as shortest active paths in the subnetwork. -/
theorem isSPNDFeasible_of_isFSPNDFeasible [Fintype V] [DecidableEq V] (ord : PathOrder N)
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V}
    (h : N.IsFSPNDFeasible ord χ T) : N.IsSPNDFeasible ord χ T := by
  obtain ⟨hsub, route, hfull, hact, hcap⟩ := h
  refine ⟨hsub, route, fun s t hst ↦ ⟨hact s t hst, fun q _ ↦ ?_⟩, hcap⟩
  have hq_full : N.IsActivePath N.mult q := fun a _ ↦ N.mult_pos a.2.2
  exact (hfull s t hst).2 q hq_full

/-- Real-valued traffic matrix `T : V × V → ℝ` is MCF-routable (multi-commodity flow routable)
under real arc capacities `cap` if there is a family of `s`–`t` flows `f_{s,t}` of value `T s t`
whose sum on every arc is at most `cap` (`main.tex:254-256, 362-364`). -/
def IsMCFRoutable [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (cap : Assignment N.graph.AdjHom ℝ) (T : V → V → ℝ) : Prop :=
  ∃ f : ∀ s t : V, Flow cap s t,
    (∀ s t : V, s ≠ t → (f s t).val = T s t) ∧
    ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), (∑ s : V, ∑ t : V, (f s t).toFun e) ≤ cap e

/-- Characterization of `IsMCFRoutable`. -/
theorem isMCFRoutable_iff [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    {cap : Assignment N.graph.AdjHom ℝ} {T : V → V → ℝ} :
    N.IsMCFRoutable cap T ↔
      ∃ f : ∀ s t : V, Flow cap s t,
        (∀ s t : V, s ≠ t → (f s t).val = T s t) ∧
        ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), (∑ s : V, ∑ t : V, (f s t).toFun e) ≤ cap e := by
  rfl

/-- A subnetwork `χ` is TOCA-feasible at retention ratio `ρ ∈ (0, 1)` if for every real traffic
matrix `T` that is MCF-routable in the full network `(N, fcap)`, the scaled traffic matrix `ρ · T`
is MCF-routable in `(N, ecap(χ))` (`main.tex:360-364`). -/
def IsTOCAFeasible [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    (ρ : ℝ) (χ : Assignment N.graph.AdjHom ℕ) : Prop :=
  N.IsSubnetwork χ ∧
  ∀ T : V → V → ℝ,
    N.IsMCFRoutable N.fcapReal T →
    N.IsMCFRoutable (N.ecapReal (fun _ _ e ↦ (χ e : ℝ))) (fun s t ↦ ρ * T s t)

/-- Characterization of `IsTOCAFeasible`. -/
theorem isTOCAFeasible_iff [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    {ρ : ℝ} {χ : Assignment N.graph.AdjHom ℕ} :
    N.IsTOCAFeasible ρ χ ↔
      N.IsSubnetwork χ ∧
      ∀ T : V → V → ℝ,
        N.IsMCFRoutable N.fcapReal T →
        N.IsMCFRoutable (N.ecapReal (fun _ _ e ↦ (χ e : ℝ))) (fun s t ↦ ρ * T s t) := by
  rfl

/-- TOCA feasibility is antitone in the retention ratio `ρ`: if `0 ≤ ρ₁ ≤ ρ₂` and `χ` is
TOCA-feasible for `ρ₂`, then `χ` is TOCA-feasible for `ρ₁` (`main.tex:946`). -/
theorem IsTOCAFeasible.mono_ratio [Fintype V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    {ρ₁ ρ₂ : ℝ} {χ : Assignment N.graph.AdjHom ℕ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hle : ρ₁ ≤ ρ₂)
    (h : N.IsTOCAFeasible ρ₂ χ) : N.IsTOCAFeasible ρ₁ χ := by
  refine ⟨h.1, fun T hT ↦ ?_⟩
  obtain ⟨f, hval, hcap⟩ := h.2 T hT
  let c : ℝ := ρ₁ / ρ₂
  have hc0 : 0 ≤ c := div_nonneg hρ₁ hρ₂.le
  have hc1 : c ≤ 1 := (div_le_one hρ₂).mpr hle
  let cap' : Assignment N.graph.AdjHom ℝ := N.ecapReal (fun _ _ e ↦ (χ e : ℝ))
  let g : ∀ s t : V, Flow cap' s t := fun s t ↦
    { toFun := (f s t).toFun.map (fun x ↦ c * x)
      mem_Icc := ⟨fun u v e ↦ mul_nonneg hc0 ((f s t).nonneg e),
        fun u v e ↦ by
          have hle1 : (f s t).toFun e ≤ cap' e := (f s t).le_upper e
          have h0 : 0 ≤ (f s t).toFun e := (f s t).nonneg e
          rw [Assignment.map_apply]
          nlinarith⟩
      conserve := fun v hvs hvt ↦ by
        have hhom : AddMonoidHom.mulLeft c (excessAt (f s t).toFun v) =
            excessAt ((f s t).toFun.map (fun x ↦ c * x)) v :=
          map_excessAt (AddMonoidHom.mulLeft c) (f s t).toFun v
        rw [← hhom, (f s t).conserve v hvs hvt, map_zero]
      excessAt_sink_nonneg := by
        have hhom : AddMonoidHom.mulLeft c (excessAt (f s t).toFun t) =
            excessAt ((f s t).toFun.map (fun x ↦ c * x)) t :=
          map_excessAt (AddMonoidHom.mulLeft c) (f s t).toFun t
        rw [← hhom]
        exact mul_nonneg hc0 (f s t).excessAt_sink_nonneg }
  refine ⟨g, fun s t hst ↦ ?_, fun u v e ↦ ?_⟩
  · rw [BoundedFlow.val_def]
    have hhom : AddMonoidHom.mulLeft c (excessAt (f s t).toFun t) =
        excessAt ((f s t).toFun.map (fun x ↦ c * x)) t :=
      map_excessAt (AddMonoidHom.mulLeft c) (f s t).toFun t
    change excessAt ((f s t).toFun.map (fun x ↦ c * x)) t = ρ₁ * T s t
    rw [← hhom]
    have hfv : excessAt (f s t).toFun t = ρ₂ * T s t := by
      rw [← BoundedFlow.val_def]
      exact hval s t hst
    rw [hfv]
    change c * (ρ₂ * T s t) = ρ₁ * T s t
    dsimp only [c]
    field_simp [hρ₂.ne']
  · calc
      ∑ s : V, ∑ t : V, (g s t).toFun e
          = c * ∑ s : V, ∑ t : V, (f s t).toFun e := by
            simp only [g, Assignment.map_apply, Finset.mul_sum]
      _ ≤ 1 * cap' e := by
            have hsum0 : 0 ≤ ∑ s : V, ∑ t : V, (f s t).toFun e :=
              Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ (f s t).nonneg e
            have := hcap e
            nlinarith
      _ = cap' e := one_mul _

/-- Helper: indicator assignment of value `q` along the arcs of a simple path `p`. -/
private noncomputable def pathAssign [DecidableEq V] {s t : V} (p : SimplePath N.graph s t)
    (q : ℝ) : Assignment N.graph.AdjHom ℝ :=
  fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then q else 0

private theorem excessAt_pathAssign [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (N.graph.AdjHom u v)] {s t : V} (p : SimplePath N.graph s t) (q : ℝ) (x : V) :
    excessAt (N.pathAssign p q) x = (if x = t then q else 0) - (if x = s then q else 0) := by
  classical
  have hsum : N.pathAssign p q = (p.arrows.map fun a ↦ Assignment.single a.2.2 q).sum := by
    funext u v e
    have haux : ∀ (l : List (Arc N.graph)), l.Nodup →
        ((l.map fun a ↦ Assignment.single a.2.2 q).sum) e =
          if (⟨u, v, e⟩ : Arc N.graph) ∈ l then q else 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        have hrec := ih hnd.2
        by_cases hEq : (⟨u, v, e⟩ : Arc N.graph) = a
        · have hnot : (⟨u, v, e⟩ : Arc N.graph) ∉ l := hEq ▸ hnd.1
          rw [hrec, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
          have hmem : (⟨u, v, e⟩ : Arc N.graph) ∈ a :: l := by
            rw [hEq]; exact List.mem_cons_self ..
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)]
          obtain ⟨a1, a2, ae⟩ := a
          rw [Assignment.single_apply]
          simp [hEq]
        · rw [Assignment.single_apply_of_ne a.2.2 q hEq, zero_add, hrec]
          simp [List.mem_cons, hEq]
    exact (haux p.arrows p.nodup_arrows).symm
  rw [hsum]
  have hwalk : ∀ {a b : V} (w : ArrowWalk N.graph.AdjHom a b),
      excessAt ((w.arrows.map fun e ↦ Assignment.single e.2.2 q).sum) x =
        (if x = b then q else 0) - (if x = a then q else 0) := by
    intro a b w
    induction w with
    | nil => simp [excessAt_zero]
    | @cons y z w e ih =>
      change N.graph.AdjHom y z at e
      rw [ArrowWalk.arrows_cons, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, excessAt_add, ih, excessAt_single]
      split_ifs <;> ring
  exact hwalk p.walk

/-- Helper: sending `q ≥ 0` units of flow along a simple `s`–`t` path produces a valid
`TauCeti.Flow`. -/
private noncomputable def pathFlow [Fintype V] [DecidableEq V] [∀ u v, Fintype (N.graph.AdjHom u v)]
    {cap : Assignment N.graph.AdjHom ℝ} (hcap : 0 ≤ cap) {s t : V} (p : SimplePath N.graph s t)
    {q : ℝ} (hq : 0 ≤ q) (hfit : ∀ a ∈ p.arrows, q ≤ cap a.2.2) : Flow cap s t where
  toFun := N.pathAssign p q
  mem_Icc := ⟨fun u v e ↦ by
      change (0 : ℝ) ≤ N.pathAssign p q e
      simp only [pathAssign]
      split_ifs <;> linarith,
    fun u v e ↦ by
      simp only [pathAssign]
      split_ifs with hmem
      · exact hfit ⟨u, v, e⟩ hmem
      · exact hcap u v e⟩
  conserve := fun v hvs hvt ↦ by
    rw [N.excessAt_pathAssign p q v]
    simp [hvt, hvs]
  excessAt_sink_nonneg := by
    rw [N.excessAt_pathAssign p q t]
    simp only [↓reduceIte]
    split_ifs <;> linarith

/-- SPR-routability implies MCF-routability (`main.tex:254-256`). -/
theorem isMCFRoutable_of_isSPRRoutable [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (N.graph.AdjHom u v)] (ord : PathOrder N)
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V}
    (h : N.IsSPRRoutable ord χ T) :
    N.IsMCFRoutable (N.ecapReal (fun _ _ e ↦ (χ e : ℝ))) (fun s t ↦ (T s t : ℝ)) := by
  classical
  obtain ⟨route, _, hcap⟩ := h
  let cap' : Assignment N.graph.AdjHom ℝ := N.ecapReal (fun _ _ e ↦ (χ e : ℝ))
  have hcap0 : 0 ≤ cap' := fun _ _ e ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsingle_le : ∀ s t (ht : 0 < T s t) (a : Arc N.graph),
      a ∈ (route s t ht).arrows → (T s t : ℝ) ≤ cap' a.2.2 := by
    intro s t ht a ha
    have hnat : T s t ≤ N.ccap a.2.2 * χ a.2.2 := by
      have hterm : (if h : 0 < T s t then
          if a ∈ (route s t h).arrows then T s t else 0 else 0) = T s t := by
        simp [ht, ha]
      calc
        T s t = if h : 0 < T s t then
            if a ∈ (route s t h).arrows then T s t else 0 else 0 := hterm.symm
        _ ≤ ∑ t' : V, if h : 0 < T s t' then
            if a ∈ (route s t' h).arrows then T s t' else 0 else 0 :=
            Finset.single_le_sum
              (f := fun t' ↦ if h : 0 < T s t' then
                if a ∈ (route s t' h).arrows then T s t' else 0 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
        _ ≤ ∑ s' : V, ∑ t' : V, if h : 0 < T s' t' then
            if a ∈ (route s' t' h).arrows then T s' t' else 0 else 0 :=
            Finset.single_le_sum
              (f := fun s' ↦ ∑ t' : V, if h : 0 < T s' t' then
                if a ∈ (route s' t' h).arrows then T s' t' else 0 else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
        _ ≤ N.ccap a.2.2 * χ a.2.2 := hcap a.2.2
    have hcast : (T s t : ℝ) ≤ ((N.ccap a.2.2 * χ a.2.2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [cap', ecapReal, Nat.cast_mul] using hcast
  let f : ∀ s t : V, Flow cap' s t := fun s t ↦
    if ht : 0 < T s t then
      N.pathFlow hcap0 (route s t ht) (Nat.cast_nonneg _) (hsingle_le s t ht)
    else
      Flow.zero hcap0
  refine ⟨f, fun s t hst ↦ ?_, fun u v e ↦ ?_⟩
  · by_cases ht : 0 < T s t
    · simp only [f, ht, ↓reduceDIte, BoundedFlow.val_def, pathFlow]
      rw [N.excessAt_pathAssign (route s t ht) (T s t : ℝ) t]
      simp [hst.symm]
    · have hT0 : T s t = 0 := by omega
      simp only [f, ht, ↓reduceDIte, Flow.val_zero]
      rw [hT0]
      simp
  · have hcast : ((∑ s : V, ∑ t : V,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0 : ℕ) : ℝ) ≤ cap' e := by
      have := hcap e
      have hreal : ((∑ s : V, ∑ t : V,
          if h : 0 < T s t then
            if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
          else 0 : ℕ) : ℝ) ≤ ((N.ccap e * χ e : ℕ) : ℝ) := by exact_mod_cast this
      simpa [cap', ecapReal, Nat.cast_mul] using hreal
    have heq : (∑ s : V, ∑ t : V, (f s t).toFun e) =
        ((∑ s : V, ∑ t : V,
          if h : 0 < T s t then
            if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
          else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : 0 < T s t
      · simp only [f, ht, ↓reduceDIte, pathFlow, pathAssign]
        split_ifs <;> simp
      · simp [f, ht, Flow.zero_toFun]
    rw [heq]
    exact hcast

/-- Link utilization of an active arc `e` under a shortest-path routing `route`, i.e.,
`(total routed load on e) / (ccap(e) · χ_e)` (`main.tex:959`). -/
noncomputable def linkUtilization [Fintype V] [DecidableEq V]
    (χ : Assignment N.graph.AdjHom ℕ) (T : TrafficMatrix V)
    (route : ∀ s t, 0 < T s t → SimplePath N.graph s t)
    {u v : V} (e : N.graph.AdjHom u v) : ℝ :=
  ((∑ s : V, ∑ t : V,
    if h : 0 < T s t then
      if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
    else 0 : ℕ) : ℝ) / ((N.ccap e * χ e : ℕ) : ℝ)

/-- An MLU at most `1` on every active arc (when all terminal pairs have a shortest active path)
guarantees SPR-routability (`main.tex:959`). -/
theorem isSPRRoutable_of_linkUtilization_le_one [Fintype V] [DecidableEq V] (ord : PathOrder N)
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V}
    (route : ∀ s t, 0 < T s t → SimplePath N.graph s t)
    (hshort : ∀ s t (h : 0 < T s t), N.IsShortestActivePath ord χ (route s t h))
    (hmlu : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 < χ e →
      N.linkUtilization χ T route e ≤ 1) :
    N.IsSPRRoutable ord χ T := by
  refine ⟨route, hshort, fun u v e ↦ ?_⟩
  by_cases hχ : 0 < χ e
  · have hpos : (0 : ℝ) < ((N.ccap e * χ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (N.ccap_pos e) hχ
    have hle := hmlu e hχ
    rw [linkUtilization, div_le_one hpos] at hle
    exact_mod_cast hle
  · have hχ0 : χ e = 0 := by omega
    have hzero : (∑ s : V, ∑ t : V,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro t _
      split_ifs with ht hmem
      · exfalso
        have hpos : 0 < χ e := (hshort s t ht).1 ⟨u, v, e⟩ hmem
        omega
      · rfl
      · rfl
    rw [hzero]
    exact Nat.zero_le _

end CapacitatedNetwork

end Papers.arxiv_2605_06319
